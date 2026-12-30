package io.nestnas.app;

import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.InetAddress;
import java.net.URI;
import java.net.URL;
import java.security.KeyStore;
import java.security.MessageDigest;
import java.security.SecureRandom;
import java.security.cert.CertPath;
import java.security.cert.CertPathValidator;
import java.security.cert.CertificateException;
import java.security.cert.CertificateFactory;
import java.security.cert.PKIXParameters;
import java.security.cert.TrustAnchor;
import java.security.cert.X509Certificate;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Set;

import javax.net.ssl.HttpsURLConnection;
import javax.net.ssl.SSLContext;
import javax.net.ssl.SSLSocketFactory;
import javax.net.ssl.TrustManager;
import javax.net.ssl.TrustManagerFactory;
import javax.net.ssl.X509TrustManager;

/**
 * Trust for NestNAS's own certificate authority, so the app works without installing it in
 * Android's settings. The CA is pinned by its SHA-256 fingerprint, which comes from the QR code
 * (or which the user compares with the one shown on the computer).
 */
final class Trust {
    private static final int SAN_DNS = 2;
    private static final int SAN_IP = 7;
    private static final String OID_NAME_CONSTRAINTS = "2.5.29.30";
    private static final String EKU_SERVER_AUTH = "1.3.6.1.5.5.7.3.1";
    private static final int MAX_CA_BYTES = 65536;

    private Trust() {}

    static String sha256Hex(byte[] b) {
        try {
            byte[] h = MessageDigest.getInstance("SHA-256").digest(b);
            StringBuilder sb = new StringBuilder();
            for (byte x : h) sb.append(String.format("%02x", x));
            return sb.toString();
        } catch (Exception e) {
            throw new RuntimeException(e);
        }
    }

    /** "A2:FC:33…" or "a2fc33…" → "a2fc33…". */
    static String normFP(String fp) {
        return fp == null ? "" : fp.replace(":", "").replace(" ", "").toLowerCase();
    }

    /** "a2fc33…" → "A2:FC:33:…" as the dashboard shows it. */
    static String prettyFP(String hex) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i + 1 < hex.length(); i += 2) {
            if (sb.length() > 0) sb.append(':');
            sb.append(hex.substring(i, i + 2).toUpperCase());
        }
        return sb.toString();
    }

    static X509Certificate parse(byte[] certBytes) throws CertificateException {
        return (X509Certificate) CertificateFactory.getInstance("X.509").generateCertificate(new ByteArrayInputStream(certBytes));
    }

    /**
     * Downloads /ca.crt from the NAS. The server's certificate is not checked for this one
     * request: the caller must compare the returned certificate's fingerprint before using it.
     */
    static byte[] fetchCA(String base) throws IOException {
        HttpURLConnection c = (HttpURLConnection) new URL(base + "/ca.crt").openConnection();
        // Never follow a redirect while TLS verification is disabled.
        c.setInstanceFollowRedirects(false);
        c.setConnectTimeout(8000);
        c.setReadTimeout(8000);
        if (c instanceof HttpsURLConnection) {
            try {
                SSLContext ctx = SSLContext.getInstance("TLS");
                ctx.init(null, new TrustManager[]{new X509TrustManager() {
                    public void checkClientTrusted(X509Certificate[] chain, String authType) {}
                    public void checkServerTrusted(X509Certificate[] chain, String authType) {}
                    public X509Certificate[] getAcceptedIssuers() { return new X509Certificate[0]; }
                }}, new SecureRandom());
                ((HttpsURLConnection) c).setSSLSocketFactory(ctx.getSocketFactory());
                ((HttpsURLConnection) c).setHostnameVerifier((h, s) -> true);
            } catch (Exception e) {
                throw new IOException(e);
            }
        }
        try {
            if (c.getResponseCode() != 200) throw new IOException("HTTP " + c.getResponseCode());
            java.io.ByteArrayOutputStream bo = new java.io.ByteArrayOutputStream();
            try (InputStream in = c.getInputStream()) {
                byte[] buf = new byte[8192];
                for (int n; bo.size() < MAX_CA_BYTES && (n = in.read(buf, 0, Math.min(buf.length, MAX_CA_BYTES - bo.size()))) > 0; ) {
                    bo.write(buf, 0, n);
                }
            }
            byte[] pem = bo.toByteArray();
            try {
                return parse(pem).getEncoded();
            } catch (CertificateException e) {
                throw new IOException("This address did not answer like NestNAS");
            }
        } finally {
            c.disconnect();
        }
    }

    /** True when url uses https and points to the same host as base. */
    static boolean hostMatches(String url, String base) {
        if (url == null || base == null) return false;
        try {
            URI u = new URI(url);
            URI b = new URI(base);
            if (!"https".equalsIgnoreCase(u.getScheme())) return false;
            String uh = stripBrackets(u.getHost());
            String bh = stripBrackets(b.getHost());
            return !uh.isEmpty() && uh.equalsIgnoreCase(bh);
        } catch (Exception e) {
            return false;
        }
    }

    private static String stripBrackets(String host) {
        if (host == null) return "";
        String h = host.trim();
        if (h.startsWith("[") && h.endsWith("]") && h.length() > 2) {
            return h.substring(1, h.length() - 1);
        }
        return h;
    }

    private static boolean isIpLiteral(String host) {
        if (host.contains(":")) return true;
        String[] parts = host.split("\\.", -1);
        if (parts.length != 4) return false;
        for (String p : parts) {
            if (p.isEmpty() || p.length() > 3) return false;
            for (int i = 0; i < p.length(); i++) {
                char c = p.charAt(i);
                if (c < '0' || c > '9') return false;
            }
        }
        return true;
    }

    /**
     * Unwraps the outer DER OCTET STRING returned by X509Certificate.getExtensionValue()
     * so the inner NameConstraints sequence can be passed to TrustAnchor.
     */
    private static byte[] nameConstraintsBytes(X509Certificate ca) {
        byte[] ext = ca.getExtensionValue(OID_NAME_CONSTRAINTS);
        if (ext == null || ext.length < 2 || ext[0] != 0x04) return null;
        int len = ext[1] & 0xFF;
        int offset = 2;
        if ((len & 0x80) != 0) {
            int count = len & 0x7F;
            if (count == 0 || count > 4 || offset + count > ext.length) return null;
            len = 0;
            for (int i = 0; i < count; i++) {
                len = (len << 8) | (ext[offset++] & 0xFF);
            }
        }
        if (len < 0 || offset + len != ext.length) return null;
        return Arrays.copyOfRange(ext, offset, ext.length);
    }

    /**
     * Validates leaf against the pinned CA: both must be within validity, ca must be a CA,
     * leaf EKU (if present) must allow serverAuth, and PKIX enforces signature plus any
     * NameConstraints defined on the CA.
     */
    static void verifyChain(X509Certificate leaf, X509Certificate ca) throws Exception {
        if (leaf == null || ca == null) throw new CertificateException("missing certificate");
        ca.checkValidity();
        leaf.checkValidity();
        if (ca.getBasicConstraints() < 0) throw new CertificateException("pinned certificate is not a CA");
        List<String> eku = leaf.getExtendedKeyUsage();
        if (eku != null && !eku.contains(EKU_SERVER_AUTH)) {
            throw new CertificateException("certificate is not valid for server authentication");
        }
        CertificateFactory cf = CertificateFactory.getInstance("X.509");
        CertPath path = cf.generateCertPath(Collections.singletonList(leaf));
        TrustAnchor anchor = new TrustAnchor(ca, nameConstraintsBytes(ca));
        Set<TrustAnchor> anchors = Collections.singleton(anchor);
        PKIXParameters params = new PKIXParameters(anchors);
        params.setRevocationEnabled(false);
        CertPathValidator.getInstance("PKIX").validate(path, params);
    }

    private static boolean sanMatchesHost(X509Certificate leaf, String host) {
        String h = stripBrackets(host);
        if (h.isEmpty()) return false;
        try {
            Collection<List<?>> sans = leaf.getSubjectAlternativeNames();
            if (sans == null) return false;
            boolean wantIp = isIpLiteral(h);
            byte[] wantIpBytes = wantIp ? InetAddress.getByName(h).getAddress() : null;
            for (List<?> san : sans) {
                if (san.size() < 2 || !(san.get(0) instanceof Integer) || !(san.get(1) instanceof String)) {
                    continue;
                }
                int type = (Integer) san.get(0);
                String value = (String) san.get(1);
                if (wantIp) {
                    if (type == SAN_IP) {
                        try {
                            if (Arrays.equals(wantIpBytes, InetAddress.getByName(value).getAddress())) {
                                return true;
                            }
                        } catch (Exception ignored) {
                            // Ignore malformed IP SAN entries.
                        }
                    }
                } else if (type == SAN_DNS && value.equalsIgnoreCase(h)) {
                    return true;
                }
            }
        } catch (Exception e) {
            return false;
        }
        return false;
    }

    /** Whether leaf is a valid certificate issued by ca for host. */
    static boolean leafOK(X509Certificate leaf, X509Certificate ca, String host) {
        if (leaf == null || ca == null || host == null) return false;
        try {
            verifyChain(leaf, ca);
            return sanMatchesHost(leaf, host);
        } catch (Exception e) {
            return false;
        }
    }

    /** Socket factory for downloads: Android's normal trust, plus the pinned NestNAS CA. */
    static SSLSocketFactory factory(X509Certificate ca) throws Exception {
        TrustManagerFactory tmf = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm());
        tmf.init((KeyStore) null);
        X509TrustManager sys = null;
        for (TrustManager t : tmf.getTrustManagers()) if (t instanceof X509TrustManager) sys = (X509TrustManager) t;
        final X509TrustManager system = sys;
        SSLContext ctx = SSLContext.getInstance("TLS");
        ctx.init(null, new TrustManager[]{new X509TrustManager() {
            public void checkClientTrusted(X509Certificate[] chain, String authType) throws CertificateException {
                system.checkClientTrusted(chain, authType);
            }

            public void checkServerTrusted(X509Certificate[] chain, String authType) throws CertificateException {
                try {
                    system.checkServerTrusted(chain, authType);
                } catch (CertificateException e) {
                    if (ca == null || chain == null || chain.length == 0) throw e;
                    try {
                        verifyChain(chain[0], ca);
                    } catch (Exception x) {
                        throw new CertificateException(x);
                    }
                }
            }

            public X509Certificate[] getAcceptedIssuers() { return system.getAcceptedIssuers(); }
        }}, new SecureRandom());
        return ctx.getSocketFactory();
    }
}
