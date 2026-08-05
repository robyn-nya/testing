// ============================================================================
//  Project Euler 416 -- "A Frog's Trip"          F(10, 10^12) mod 10^9
// ============================================================================
//
//  THE MODEL
//  ---------
//  A round trip is 2m independent monotone passes, and a pass is exactly a
//  subset of the cells containing 1 and n with no gap larger than 3.  So
//
//      F(m,n) = # of 2m-tuples of such subsets whose UNION misses <= 1 cell.
//
//  Per pass, the state is "cells since the last landing" in {0,1,2}: the
//  tribonacci automaton, x^3 = x^2 + x + 1.  The 2m passes are exchangeable,
//  so the joint state lives in Sym^{2m}(Z^3) -- represented here as a
//  homogeneous polynomial of degree 2m in (x0,x1,x2), dimension C(2m+2,2)
//  = 231 for m = 10, rather than 3^20 ~ 3.5e9.  One cell-step is a
//  substitution:
//
//      P  <-  P(x0+x1, x0+x2, x0)  -  P(x1, x2, 0)
//             \--- each pass steps ---/  \-- "every pass skips" --/
//
//  A cell is unvisited exactly when the second branch is taken, so tagging it
//  with a dual unit eps (eps^2 = 0) counts "at most one unvisited" for free.
//  Start from x0^{2m}, iterate n-1 times, read the coefficient of x0^{2m}.
//
//  THE ROUTE ("no matrices")
//  -------------------------
//  This program never builds, stores, or multiplies a matrix.  The only
//  objects are the 3-variable polynomial above and univariate polynomials.
//
//    1. Iterate the substitution to generate terms of the sequence.
//    2. Berlekamp-Massey over F_p recovers its characteristic polynomial.
//    3. Measured structure (verified for m = 2..10): if q0 is the minimal
//       polynomial of the *fully covered* count, then the minimal polynomial
//       of the answer is exactly
//                          q1(x) = x * q0(x)^2.
//       Double poles are precisely the first-order perturbation (eps) showing
//       up in the spectrum -- differentiating a rational function squares its
//       denominator.  deg q0 = m(2m+1) = 210, so we recover 211 coefficients
//       instead of 422, from ~440 terms instead of ~880.
//    4. 10^9 = 2^9 * 5^9 is NOT a field, so Berlekamp-Massey cannot run there.
//       Instead run it over many 31-bit prime fields and reconstruct the
//       integer q0 with Garner's mixed-radix algorithm, evaluating the digit
//       expansion directly mod 10^9 -- no bignums are ever needed.
//    5. Fiduccia: x^N mod q1 by repeated squaring.  Legal over Z/10^9 because
//       q1 is MONIC -- polynomial division by a monic polynomial works over
//       any commutative ring.  Dot with the initial terms.
//
//  Cost is dominated by step 1; the jump from n = 440 to n = 10^12 is free.
// ============================================================================

#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>

using namespace std;
using u64 = unsigned long long;
using u128 = __uint128_t;

static const u64 ANS_MOD = 1000000000ULL;   // 2^9 * 5^9, deliberately composite

// ---------------------------------------------------------------------------
//  Sym^d(Z^3): homogeneous polynomials of degree d in x0, x1, x2
// ---------------------------------------------------------------------------

struct Dual { u64 a, b; };                  // a + b*eps,  eps^2 = 0

struct SymSpace {
    int d, dim;
    vector<array<int,3>> mon;               // index -> (e0,e1,e2)
    vector<int> id;                         // (e0*(d+1) + e1) -> index
    vector<vector<u64>> binom;              // binomials reduced mod `mod`
    u64 mod;

    SymSpace(int d_, u64 mod_) : d(d_), mod(mod_) {
        id.assign((d+1)*(d+1), -1);
        for (int a = 0; a <= d; a++)
            for (int b = 0; a + b <= d; b++) {
                id[a*(d+1) + b] = mon.size();
                mon.push_back({a, b, d - a - b});
            }
        dim = mon.size();
        binom.assign(d+1, vector<u64>(d+1, 0));
        for (int i = 0; i <= d; i++) {
            binom[i][0] = 1 % mod;
            for (int j = 1; j <= i; j++) binom[i][j] = (binom[i-1][j-1] + binom[i-1][j]) % mod;
        }
    }
    inline int at(int e0, int e1) const { return id[e0*(d+1) + e1]; }

    // P <- P(x0+x1, x0+x2, x0) - P(x1,x2,0), tracking only the covered count.
    void step(vector<u64>& P) const {
        vector<u64> Q(dim, 0);
        for (int t = 0; t < dim; t++) {
            u64 v = P[t];
            if (!v) continue;
            const int a = mon[t][0], b = mon[t][1], c = mon[t][2];
            for (int i = 0; i <= a; i++) {
                const u64 ca = binom[a][i];
                if (!ca) continue;
                const u64 w0 = ca * v % mod;
                for (int j = 0; j <= b; j++) {
                    u64& q = Q[at(i + j + c, a - i)];
                    q = (q + w0 * binom[b][j]) % mod;
                }
            }
        }
        // P(x1,x2,0): monomial (a,b,c) survives iff c == 0, landing on (0,a,b).
        for (int a = 0; a <= d; a++) {
            u64 v = P[at(a, d - a)];
            if (!v) continue;
            u64& q = Q[at(0, a)];
            q = (q + mod - v) % mod;
        }
        P.swap(Q);
    }

    // Same, but the subtracted branch is re-added carrying one eps.
    void stepDual(vector<Dual>& P) const {
        vector<Dual> Q(dim, {0,0});
        for (int t = 0; t < dim; t++) {
            const Dual v = P[t];
            if (!v.a && !v.b) continue;
            const int a = mon[t][0], b = mon[t][1], c = mon[t][2];
            for (int i = 0; i <= a; i++) {
                const u64 ca = binom[a][i];
                if (!ca) continue;
                for (int j = 0; j <= b; j++) {
                    const u64 w = ca * binom[b][j] % mod;
                    Dual& q = Q[at(i + j + c, a - i)];
                    q.a = (q.a + w * v.a) % mod;
                    q.b = (q.b + w * v.b) % mod;
                }
            }
        }
        for (int a = 0; a <= d; a++) {
            const Dual v = P[at(a, d - a)];
            if (!v.a && !v.b) continue;
            Dual& q = Q[at(0, a)];
            q.a = (q.a + mod - v.a) % mod;              // drop the uncovered branch
            q.b = (q.b + mod - v.b + v.a) % mod;        // ... and re-add it at order eps
        }
        P.swap(Q);
    }
};

// Terms of the fully-covered count, F_cov(m, i+1) for i = 0..cnt-1, mod p.
static vector<u64> coveredTerms(int m, int cnt, u64 p) {
    SymSpace S(2*m, p);
    vector<u64> P(S.dim, 0); P[S.at(S.d, 0)] = 1 % p;
    vector<u64> out; out.reserve(cnt);
    const int top = S.at(S.d, 0);
    for (int i = 0; i < cnt; i++) { out.push_back(P[top]); S.step(P); }
    return out;
}

// Terms of the answer itself, F(m, i+1) for i = 0..cnt-1, mod p.
static vector<u64> answerTerms(int m, int cnt, u64 p) {
    SymSpace S(2*m, p);
    vector<Dual> P(S.dim, {0,0}); P[S.at(S.d, 0)] = {1 % p, 0};
    vector<u64> out; out.reserve(cnt);
    const int top = S.at(S.d, 0);
    for (int i = 0; i < cnt; i++) { out.push_back((P[top].a + P[top].b) % p); S.stepDual(P); }
    return out;
}

// ---------------------------------------------------------------------------
//  Small number theory
// ---------------------------------------------------------------------------

static u64 powmod(u64 b, u64 e, u64 p) {
    u64 r = 1 % p; b %= p;
    while (e) { if (e & 1) r = (u128)r * b % p; b = (u128)b * b % p; e >>= 1; }
    return r;
}

static bool isPrime(u64 n) {
    if (n < 2) return false;
    for (u64 q : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n % q == 0) return n == q;
    }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (u64 a : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool ok = false;
        for (int i = 1; i < s; i++) { x = (u128)x * x % n; if (x == n - 1) { ok = true; break; } }
        if (!ok) return false;
    }
    return true;
}

// Berlekamp-Massey over F_p.  Returns c with s[n] = sum_j c[j]*s[n-1-j].
static vector<u64> berlekampMassey(const vector<u64>& s, u64 p) {
    vector<u64> cur, last; u64 lastFail = 0, lastDelta = 0;
    for (size_t i = 0; i < s.size(); i++) {
        u64 t = 0;
        for (size_t j = 0; j < cur.size(); j++) t = (t + (u128)cur[j] * s[i-1-j]) % p;
        u64 delta = (s[i] + p - t) % p;
        if (!delta) continue;
        if (cur.empty()) { cur.assign(i + 1, 0); lastFail = i; lastDelta = delta; continue; }
        const u64 k = (u128)delta * powmod(lastDelta, p - 2, p) % p;
        vector<u64> nxt(i - lastFail - 1, 0);
        nxt.push_back(k);
        for (size_t j = 0; j < last.size(); j++) nxt.push_back((p - (u64)((u128)last[j] * k % p)) % p);
        if (nxt.size() < cur.size()) nxt.resize(cur.size());
        for (size_t j = 0; j < cur.size(); j++) nxt[j] = (nxt[j] + cur[j]) % p;
        if (i - lastFail + last.size() >= cur.size()) { last = cur; lastFail = i; lastDelta = delta; }
        cur.swap(nxt);
    }
    return cur;
}

// BM coefficients -> monic characteristic polynomial, low degree first.
static vector<u64> toCharPoly(const vector<u64>& c, u64 p) {
    vector<u64> q(c.size() + 1, 0);
    q[c.size()] = 1 % p;
    for (size_t j = 0; j < c.size(); j++) q[c.size() - 1 - j] = (p - c[j]) % p;
    return q;
}

// ---------------------------------------------------------------------------
//  Polynomials over Z/ANS_MOD.  Division is only ever by a MONIC polynomial,
//  which is exactly why a composite modulus is harmless here.
// ---------------------------------------------------------------------------

static vector<u64> polyMul(const vector<u64>& A, const vector<u64>& B) {
    vector<u64> C(A.size() + B.size() - 1, 0);
    for (size_t i = 0; i < A.size(); i++) {
        if (!A[i]) continue;
        const u64 a = A[i];
        for (size_t j = 0; j < B.size(); j++) C[i+j] = (C[i+j] + a * B[j]) % ANS_MOD;
    }
    return C;
}

static void polyRemMonic(vector<u64>& A, const vector<u64>& q) {
    const int R = (int)q.size() - 1;                    // q monic of degree R
    for (int i = (int)A.size() - 1; i >= R; i--) {
        const u64 co = A[i];
        if (!co) continue;
        A[i] = 0;
        for (int j = 0; j < R; j++)
            A[i - R + j] = (A[i - R + j] + ANS_MOD - co * q[j] % ANS_MOD) % ANS_MOD;
    }
    A.resize(R);
}

// x^N mod q, q monic.
static vector<u64> xPowMod(u64 N, const vector<u64>& q) {
    const int R = (int)q.size() - 1;
    vector<u64> res(R, 0), base(R, 0);
    res[0] = 1 % ANS_MOD;
    if (R == 1) { base[0] = q[0] ? (ANS_MOD - q[0]) % ANS_MOD : 0; }
    else base[1] = 1;
    while (N) {
        if (N & 1) { auto t = polyMul(res, base); polyRemMonic(t, q); res = t; }
        N >>= 1;
        if (N) { auto t = polyMul(base, base); polyRemMonic(t, q); base = t; }
    }
    return res;
}

// ---------------------------------------------------------------------------
//  The pipeline
// ---------------------------------------------------------------------------

struct Reconstructed { vector<u64> q0; long double maxBits; bool trusted; };

// Multi-modular Berlekamp-Massey + Garner, evaluated straight into Z/10^9.
static Reconstructed recoverQ0(int m, int ord0, bool verbose) {
    const int terms = 2 * ord0 + 24;
    vector<u64> primes;
    vector<vector<u64>> residues;                       // residues[k] = q0 mod primes[k]

    u64 cand = (1ULL << 31) - 1;
    long double logP = 0.0L, maxAbs = 0.0L;
    Reconstructed out; out.trusted = false;

    while (true) {
        // ---- add a batch of primes ----
        for (int added = 0, rejected = 0; added < 16; ) {
            while (!isPrime(cand)) cand -= 2;
            const u64 p = cand; cand -= 2;
            auto seq = coveredTerms(m, terms, p);
            auto c   = berlekampMassey(seq, p);
            if ((int)c.size() != ord0) {                // unlucky prime, discard
                if (++rejected > 40) {
                    fprintf(stderr, "deg q0 is %zu, not the assumed %d -- check ord0 = m(2m+1)\n",
                            c.size(), ord0);
                    exit(1);
                }
                continue;
            }
            primes.push_back(p);
            residues.push_back(toCharPoly(c, p));
            logP += logl((long double)p);
            added++;
        }

        // ---- Garner: mixed-radix digits, evaluated mod 10^9 and in long double ----
        const int K = primes.size();
        // prefixInv[j] = (p_0 * ... * p_{j-1})^{-1} mod p_j
        vector<u64> prefixInv(K, 1);
        for (int j = 0; j < K; j++) {
            u64 pref = 1;
            for (int i = 0; i < j; i++) pref = (u128)pref * (primes[i] % primes[j]) % primes[j];
            prefixInv[j] = powmod(pref, primes[j] - 2, primes[j]);
        }

        out.q0.assign(ord0 + 1, 0);
        maxAbs = 0.0L;

        // Garner on one residue vector.  Returns the value mod 10^9, and its
        // true magnitude in `apx`.  Note the magnitude is only meaningful when
        // the represented integer is SMALL relative to P: then the high digits
        // are zero and the long double sum carries no cancellation.  A small
        // NEGATIVE integer looks like P - |x| here, which long double cannot
        // resolve -- so the caller reconstructs the negation as well and keeps
        // whichever of the two came out small.  No subtraction, no cancellation.
        auto garner = [&](const vector<u64>& r, long double& apx) -> u64 {
            vector<u64> x(K);
            for (int j = 0; j < K; j++) {
                u64 cur = r[j] % primes[j], mult = 1;
                for (int i = 0; i < j; i++) {
                    cur = (cur + primes[j] - (u64)((u128)mult * x[i] % primes[j])) % primes[j];
                    mult = (u128)mult * (primes[i] % primes[j]) % primes[j];
                }
                x[j] = (u128)cur * prefixInv[j] % primes[j];
            }
            u64 valMod = 0, radixMod = 1;
            long double valApx = 0.0L, radixApx = 1.0L;
            for (int j = 0; j < K; j++) {
                valMod = (valMod + (u64)(x[j] % ANS_MOD) * radixMod) % ANS_MOD;
                radixMod = radixMod * (primes[j] % ANS_MOD) % ANS_MOD;
                valApx += (long double)x[j] * radixApx;
                radixApx *= (long double)primes[j];
            }
            apx = valApx;
            return valMod;
        };

        vector<u64> pos(K), neg(K);
        for (int t = 0; t <= ord0; t++) {
            for (int j = 0; j < K; j++) {
                pos[j] = residues[j][t] % primes[j];
                neg[j] = (primes[j] - pos[j]) % primes[j];
            }
            long double apxPos, apxNeg;
            const u64 vPos = garner(pos, apxPos);
            const u64 vNeg = garner(neg, apxNeg);
            if (apxPos <= apxNeg) { out.q0[t] = vPos;                              maxAbs = max(maxAbs, apxPos); }
            else                  { out.q0[t] = (ANS_MOD - vNeg) % ANS_MOD;        maxAbs = max(maxAbs, apxNeg); }
        }

        out.maxBits = (maxAbs > 0 ? logl(maxAbs) / logl(2.0L) : 0.0L);
        const long double headroom = logP / logl(2.0L) - out.maxBits;
        if (verbose)
            printf("    %3d primes (%.0Lf bits)   largest |coeff of q0| ~ 2^%.0Lf   headroom %.0Lf bits\n",
                   K, logP / logl(2.0L), out.maxBits, headroom);
        if (K > 512) { fprintf(stderr, "runaway reconstruction: %d primes, still no headroom\n", K); exit(1); }
        if (headroom > 64) { out.trusted = true; return out; }   // comfortably reconstructed
    }
}

// F(m, n) mod 10^9 via the full route.
static u64 solve(int m, u64 n, bool verbose) {
    const int ord0 = m * (2*m + 1);                     // measured: deg q0
    const int R    = 2 * ord0 + 1;                      // deg q1 = deg(x * q0^2)

    if (verbose) printf("  m=%d  deg q0 = %d,  deg q1 = %d\n", m, ord0, R);

    auto rec = recoverQ0(m, ord0, verbose);
    if (!rec.trusted) { fprintf(stderr, "reconstruction failed\n"); exit(1); }

    // q1 = x * q0^2   (the double pole predicted by the eps-perturbation)
    vector<u64> q1 = polyMul(rec.q0, rec.q0);
    q1.insert(q1.begin(), 0);
    if ((int)q1.size() != R + 1) { fprintf(stderr, "degree mismatch\n"); exit(1); }

    // Initial terms + a healthy margin used to validate q1 empirically.
    const int haveN = R + 400;
    auto t = answerTerms(m, haveN, ANS_MOD);

    int checked = 0;
    for (int i = R; i < haveN; i++) {
        u64 acc = 0;
        for (int j = 0; j <= R; j++) acc = (acc + q1[j] * t[i - R + j]) % ANS_MOD;
        if (acc != 0) { fprintf(stderr, "q1 does not annihilate the sequence at i=%d\n", i); exit(1); }
        checked++;
    }
    if (verbose) printf("    q1 = x*q0^2 annihilates %d independent terms mod 10^9  [OK]\n", checked);

    if (n - 1 < (u64)R) return t[n - 1];                // below the recurrence horizon

    auto e = xPowMod(n - 1, q1);                        // x^{n-1} mod q1
    u64 acc = 0;
    for (int j = 0; j < R; j++) acc = (acc + e[j] * t[j]) % ANS_MOD;
    return acc;
}

// ---------------------------------------------------------------------------

int main() {
    setvbuf(stdout, nullptr, _IONBF, 0);
    printf("Project Euler 416 -- A Frog's Trip\n");
    printf("=================================\n\n");

    printf("[1] direct substitution DP, checked against the published values\n");
    struct { int m; u64 n; u64 want; } known[] = {
        {1, 3, 4}, {1, 4, 15}, {1, 5, 46}, {2, 3, 16}, {2, 100, 429619151},
    };
    for (auto& k : known) {
        const u64 got = answerTerms(k.m, k.n, ANS_MOD).back();
        printf("    F(%d,%-4llu) mod 1e9 = %-10llu expected %-10llu %s\n",
               k.m, k.n, got, k.want, got == k.want ? "OK" : "MISMATCH");
        if (got != k.want) return 1;
    }

    printf("\n[2] end-to-end route (multi-modular BM + Garner + Fiduccia)\n");
    for (auto& k : known) {
        const u64 got = solve(k.m, k.n, false);
        printf("    F(%d,%-4llu) mod 1e9 = %-10llu expected %-10llu %s\n",
               k.m, k.n, got, k.want, got == k.want ? "OK" : "MISMATCH");
        if (got != k.want) return 1;
    }

    printf("\n[2b] Fiduccia jump vs. brute iteration, well past the recurrence horizon\n");
    struct { int m; u64 n; } cross[] = { {3, 500}, {4, 900}, {5, 1500} };
    for (auto& c : cross) {
        const u64 direct = answerTerms(c.m, c.n, ANS_MOD).back();
        const u64 jumped = solve(c.m, c.n, false);
        printf("    F(%d,%-5llu) mod 1e9   iterated %-10llu jumped %-10llu %s\n",
               c.m, c.n, direct, jumped, direct == jumped ? "OK" : "MISMATCH");
        if (direct != jumped) return 1;
    }

    printf("\n[3] F(10, 10^12) mod 10^9\n");
    const u64 ans = solve(10, 1000000000000ULL, true);
    printf("\n    F(10, 10^12) mod 10^9 = %09llu\n", ans);
    return 0;
}
