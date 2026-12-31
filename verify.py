#!/usr/bin/env python3
"""Checks for "When does one recurrence count constant-stress arrays at every width?"

Standard library only.  Run:  python3 verify.py      (under a minute)

T(M,s;n,k)  = number of (n+1) x (k+1) arrays with entries 0..M in which every 2x2 block
              a b / c d has |a + d - b - c| = s.
T*(M,s;n,k) = the same count with no two horizontally or vertically adjacent entries equal.
"""
import itertools, sys, time
from collections import defaultdict

P61 = (1 << 61) - 1
FAILED = []

def report(name, ok, detail=""):
    print(("PASS  " if ok else "FAIL  ") + name + (("   [" + detail + "]") if detail else ""), flush=True)
    if not ok:
        FAILED.append(name)

# ------------------------------------------------------------------ counts from the definition
def naive(M, s, N, K, tilted=False):
    """Every array, every block, nothing clever."""
    total = 0
    for a in itertools.product(range(M + 1), repeat=N * K):
        if any(abs(a[i*K+j] + a[(i+1)*K+j+1] - a[i*K+j+1] - a[(i+1)*K+j]) != s
               for i in range(N - 1) for j in range(K - 1)):
            continue
        if tilted and (any(a[i*K+j] == a[i*K+j+1] for i in range(N) for j in range(K - 1)) or
                       any(a[i*K+j] == a[(i+1)*K+j] for i in range(N - 1) for j in range(K))):
            continue
        total += 1
    return total

def direct(M, s, k, nmax, tilted=False):
    """Row-by-row count from the definition (integers only, no theory)."""
    K = k + 1
    def successors(a):
        out = []
        def grow(j, row):
            if j == K:
                out.append(tuple(row)); return
            for d in (s, -s):
                x = a[j] + row[-1] - a[j-1] + d
                if 0 <= x <= M and not (tilted and (x == a[j] or x == row[-1])):
                    grow(j + 1, row + [x])
        for x in range(M + 1):
            if not (tilted and x == a[0]):
                grow(1, [x])
        return out
    cur = {a: 1 for a in itertools.product(range(M + 1), repeat=K)
           if not (tilted and any(a[j] == a[j+1] for j in range(K - 1)))}
    memo, out = {}, []
    for _ in range(nmax):
        new = defaultdict(int)
        for a, c in cur.items():
            if a not in memo:
                memo[a] = successors(a)
            for b in memo[a]:
                new[b] += c
        cur = new
        out.append(sum(cur.values()))
    return out

# ------------------------------------------------------------------ Theorem 2
def pair_weights(M, s, K):
    """{(a,b): number of column residue vectors c with these two window sizes}, 2M < 3s."""
    g = 2 * s
    allowed = [sum(1 << r for r in range(g) if (r + c) % g <= M) for c in range(g)]
    state = {((1 << g) - 1, (1 << g) - 1): 1}
    for j in range(K):
        new = defaultdict(int)
        for (x, y), w in state.items():
            for c in range(g):
                u, v = x & allowed[c], y & allowed[(c + s * (j % 2)) % g]
                if u and v:
                    new[u, v] += w
        state = new
    out = defaultdict(int)
    for (x, y), w in state.items():
        out[bin(x).count("1"), bin(y).count("1")] += w
    return dict(out)

def theorem2(M, s, k, nmax):
    W, out = pair_weights(M, s, k + 1), []
    for n in range(1, nmax + 1):
        N = n + 1
        q, r = divmod(sum(w * a ** ((N + 1) // 2) * b ** (N // 2) for (a, b), w in W.items()), 2 * s)
        assert r == 0
        out.append(q)
    return out

# ------------------------------------------------------------------ Theorem 3
def claimed_pairs(M, s):
    out = set()
    e = M - s
    for a in range(1, 2 * s + 1):
        for b in range(1, 2 * s + 1):
            lo, hi = min(a, b), max(a, b)
            if e < 0:
                ok = a + b <= 2 * M + 2 - s
            else:
                ok = hi <= s + lo // 2 if lo <= 2 * e + 2 else a + b <= s + 2 * e + 2
            if ok:
                out.add((a, b))
    return out

def factors(M, s):
    """Products with (x - sqrt p) and products with (x^2 - p)."""
    d = defaultdict(set)
    for a, b in claimed_pairs(M, s):
        d[a * b].add(a == b)
    single = sorted(p for p, v in d.items() if v == {True})
    double = sorted(p for p, v in d.items() if v != {True})
    return single, double

def char_poly(M, s):
    single, double = factors(M, s)
    poly = [1]                                       # leading coefficient first
    def times(p, f):
        r = [0] * (len(p) + len(f) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(f):
                r[i + j] += x * y
        return r
    for p in single:
        poly = times(poly, [1, -round(p ** 0.5)])
    for p in double:
        poly = times(poly, [1, 0, -p])
    return poly

def minimal_order(seq):
    """Berlekamp-Massey modulo the prime 2^61 - 1."""
    C, B, L, m, b = [1], [1], 0, 1, 1
    for i, si in enumerate(seq):
        d = si % P61
        for j in range(1, min(L, len(C) - 1) + 1):
            d = (d + C[j] * seq[i - j]) % P61
        if d == 0:
            m += 1; continue
        T, co = C[:], d * pow(b, P61 - 2, P61) % P61
        C += [0] * (len(B) + m - len(C))
        for j, x in enumerate(B):
            C[j + m] = (C[j + m] - co * x) % P61
        if 2 * L <= i:
            L, B, b, m = i + 1 - L, T, d, 1
        else:
            m += 1
    return L

# ------------------------------------------------------------------ Theorem 1, case M < 2s
def matrix_classes(M, s, K, tilted):
    """Each column residue vector (c_0 = 0) gives a pair of row-to-row matrices, stored as bit masks."""
    g = 2 * s
    def matrix(pi, pj, c, d):
        mask = 0
        for u in range(g):
            for v in range(g):
                a = (u + c + s * (pi & pj)) % g
                b = (u + d + s * (pi & (1 - pj))) % g
                e = (v + c + s * ((1 - pi) & pj)) % g
                f = (v + d + s * ((1 - pi) & (1 - pj))) % g
                if max(a, b, e, f) <= M and abs(a + f - b - e) == s \
                        and not (tilted and (a == b or e == f or a == e or b == f)):
                    mask |= 1 << (u * g + v)
        return mask
    tab = {(pj, c, d): (matrix(0, pj, c, d), matrix(1, pj, c, d))
           for pj in (0, 1) for c in range(g) for d in range(g)}
    full = (1 << (g * g)) - 1
    state = {(full, full, 0): 1}
    for j in range(K - 1):
        new = defaultdict(int)
        for (x, y, c), w in state.items():
            for d in range(g):
                p, q = tab[j % 2, c, d]
                if x & p:
                    new[x & p, y & q, d] += w
        state = new
    out = defaultdict(int)
    for (x, y, _), w in state.items():
        out[x, y] += w
    return out

def residue_count(M, s, k, nmax, tilted=False, mod=None):
    g, out = 2 * s, [0] * nmax
    for (x, y), w in matrix_classes(M, s, k + 1, tilted).items():
        rows = [[[v for v in range(g) if z >> (u * g + v) & 1] for u in range(g)] for z in (x, y)]
        cur = [1] * g
        for n in range(nmax):
            nxt = [0] * g
            for u, c in enumerate(cur):
                if c:
                    for v in rows[n % 2][u]:
                        nxt[v] += c
            cur = [z % mod for z in nxt] if mod else nxt
            out[n] += w * sum(cur)
            if mod:
                out[n] %= mod
    return out

# ------------------------------------------------------------------ the constructions in Lemma 5
def construct(M, s, a, b):
    """Arcs used in the proof for a claimed pair a <= b: (arcs for even columns, arcs for odd columns).
    Every arc is given by its starting point and has length q = 2s-M-1.  Case numbers as in the text."""
    q, e, g = 2 * s - M - 1, M - s, 2 * s
    def cover(start, length):
        """Write [start, start+length) as a union of arcs of length q."""
        assert length >= q
        out = [start + i * q for i in range(length // q)]
        if length % q:
            out.append(start + length - q)
        return out
    if b >= s:                                                                    # case 1
        u, v, w = s - (a + 1) // 2, s - a // 2, b - a
        for tau in range((a + 1) // 2 + 1):
            if min(u, max(0, v - tau)) == w:
                E, O = cover(0, u), cover(s - tau, v)
                return (O, E, 1) if a == 1 else (E, O, 1)
        raise AssertionError("no tau")
    if a >= e + 2:                                                                # case 3
        z = a + b - e - 1
        return cover(z, g - z), [a], 3
    if b >= g - 3 * q:                                                            # case 2
        return cover(b, g - b), cover(a, s - a), 2
    if a >= 2 or 2 * q >= s:                                                      # case 4
        z = g - 3 * q
        return cover(z, 3 * q), [a, b + s], 4
    if b == 1:                                                                    # case 5, 2q = s-1
        return [0, 1, s], [q + 1, 3 * q + 2], 5
    return [0, b - 1, s], [b - 1 + q, s + q], 5

def check_constructions(smax):
    seen, cnt = set(), 0
    for s in range(2, smax + 1):
        for M in range(s, (3 * s - 1) // 2 + 1):
            q, g = 2 * s - M - 1, 2 * s
            arc = lambda c: {(c + i) % g for i in range(q)}
            for a, b in claimed_pairs(M, s):
                if a > b:
                    continue
                E, O, case = construct(M, s, a, b)
                if len(E) > 3 or len(O) > 2:
                    return False, cnt, seen, (M, s, a, b, "too many arcs")
                e_, o_, os = set().union(*map(arc, E)), set().union(*map(arc, O)), set().union(*(arc(c + s) for c in O))
                if (g - len(e_ | o_), g - len(e_ | os)) != (a, b):
                    return False, cnt, seen, (M, s, a, b, case)
                seen.add(case); cnt += 1
    return True, cnt, seen, None

# ================================================================== the checks
def main():
    t0 = time.time()

    # 0. the two definition-only counters agree
    ok, cnt = True, 0
    for M, s, N, K in [(1,1,3,3),(2,1,3,3),(2,2,3,3),(3,1,3,3),(3,2,3,3),(3,3,3,3),(3,4,3,3),(4,3,3,2),(4,4,2,3),(5,3,2,3)]:
        for tl in (False, True):
            cnt += 1
            ok &= naive(M, s, N, K, tl) == direct(M, s, K - 1, N - 1, tl)[-1]
    report("0. two independent counters written from the definition agree", ok, f"{cnt} cases")

    # 1. Hardin's published terms
    pub = {("A234227", 4, 3): [[104,436,1824,7696,32384,137536],[436,1560,5612,20724,76972,293316],[1824,5612,17448,56936,188040,648536]],
           ("A234564", 4, 4): [[70,220,618,1954,5506,17518],[220,546,1240,3384,8416,24420],[618,1240,2390,5710,12750,33946]]}
    ok = all(theorem2(M, s, k + 1, 6) == row and direct(M, s, k + 1, 6) == row
             for (_, M, s), rows in pub.items() for k, row in enumerate(rows))
    report("1. direct count and Theorem 2 both give Hardin's published terms (A234227, A234564)", ok, "36 terms")

    # 2. Theorem 2 against direct counts
    ok, cnt = True, 0
    for s in range(1, 9):
        for M in range(1, 12):
            if 2 * M < 3 * s:
                for k in range(1, 5):
                    if (M + 1) ** (k + 1) <= 8000:
                        cnt += 7
                        ok &= direct(M, s, k, 7) == theorem2(M, s, k, 7)
    report("2. Theorem 2 = direct count whenever 2M < 3s", ok, f"{cnt} values")

    # 3. Theorem 3: attained pairs
    ok_in, ok_all, cnt, early = True, True, 0, []
    for s in range(2, 11):
        for M in range((s + 1) // 2, (3 * s - 1) // 2 + 1):
            claim, start = claimed_pairs(M, s), 2 if M <= s else 4
            for k in range(1, 7):
                got = set(pair_weights(M, s, k + 1)); cnt += 1
                ok_in &= got <= claim
                if k >= start:
                    ok_all &= got == claim
    report("3a. no pair outside the claimed set ever occurs", ok_in, f"{cnt} (M,s,k), s<=10")
    report("3b. every claimed pair occurs from k=2 (M<=s) or k=4 (M>s)", ok_all)

    ok, cnt, seen, where = check_constructions(40)
    report("3c. the explicit constructions in the proof do what the proof says", ok,
           f"{cnt} pairs, s<=40, cases used {sorted(seen)}" + (f", fails at {where}" if where else ""))

    # 4. minimal orders, measured from the numbers and predicted by Theorem 3
    hardin = {(4,3):("A234227",16),(4,4):("A234564",14),(5,5):("A234681",18),(6,5):("A234690",29),(7,7):("A234728",30),(3,4):("A235289",6)}
    ok, lines = True, []
    for (M, s), (name, h) in hardin.items():
        pred = len(char_poly(M, s)) - 1
        for k in ((2, 3, 5) if M <= s else (4, 5, 6)):
            seq = [x % P61 for x in theorem2(M, s, k, 2 * pred + 12)]
            ok &= minimal_order(seq) == pred == h
        lines.append(f"{name}:{pred}")
    report("4. measured minimal order = predicted order = Hardin's empirical order", ok, " ".join(lines))

    # 5. the predicted recurrence annihilates every column
    ok, cnt = True, 0
    for s in range(2, 8):
        for M in range((s + 1) // 2, (3 * s - 1) // 2 + 1):
            cp = char_poly(M, s); D = len(cp) - 1
            for k in range(1, 7):
                q = theorem2(M, s, k, D + 6)
                ok &= all(sum(c * q[n - i] for i, c in enumerate(cp)) == 0 for n in range(D, len(q))); cnt += 1
    report("5. one explicit recurrence per (M,s) holds at every width tried", ok, f"{cnt} (M,s,k), exact integers")

    # 6. Theorem 1, M < 2s : residue model against direct counts, plain and tilted
    ok, cnt = True, 0
    for s in range(1, 5):
        for M in range(1, 2 * s):
            for k in range(1, 5):
                if (M + 1) ** (k + 1) <= 5000:
                    for tl in (False, True):
                        cnt += 6
                        ok &= direct(M, s, k, 6, tl) == residue_count(M, s, k, 6, tl)
    report("6. residue model = direct count for every M < 2s, plain and tilted", ok, f"{cnt} values")

    # 7. Theorem 1, M >= 2s : lower bound; the exceptional tilted cases
    ok, cnt = True, 0
    for s in range(1, 4):
        for M in range(2 * s, 2 * s + 3):
            for k in range(1, 5):
                if (M + 1) ** (k + 1) <= 8000:
                    for tl in (False, True):
                        if tl and (M, s) in ((2, 1), (3, 1)):
                            continue
                        d = direct(M, s, k, 5, tl)
                        for n, v in enumerate(d, 1):
                            cnt += 1
                            ok &= v >= 2 ** (((n + 1) // 2) * ((k + 1) // 2))
    report("7a. T, T* >= 2^(floor((n+1)/2) floor((k+1)/2)) for M >= 2s", ok, f"{cnt} values")
    ok = all(direct(2, 1, k, 6, True) == [0] * 6 and direct(3, 1, k, 6, True) == [8] * 6 for k in range(1, 6))
    report("7b. exceptions: T* = 0 for (M,s)=(2,1) and T* = 8 for (3,1)", ok)

    # 8. tilted orders found by Hardin
    ok, lines = True, []
    for (M, s), (name, h) in {(5,4):("A235098",23),(5,5):("A235186",27)}.items():
        got = [minimal_order(residue_count(M, s, k, 70, True, P61)) for k in (4, 5)]
        ok &= got == [h, h]; lines.append(f"{name}:{got}")
    report("8. tilted version: measured orders match Hardin's", ok, " ".join(lines))

    print(f"\n{'ALL CHECKS PASSED' if not FAILED else 'FAILED: ' + ', '.join(FAILED)}   ({time.time() - t0:.0f} s)")
    if "--tables" in sys.argv:
        print("\nOrders of the common recurrence")
        for s in range(2, 9):
            print(" s=%d: " % s + "  ".join(f"M={M}:{len(char_poly(M, s)) - 1}" for M in range((s + 1) // 2, (3 * s - 1) // 2 + 1)))
        print("\nFactored characteristic polynomials")
        for (M, s) in [(4,3),(4,4),(5,4),(5,5),(6,5),(7,5),(6,6),(7,6),(7,7),(3,4)]:
            a, b = factors(M, s)
            print(f" M={M} s={s} order {len(a)+2*len(b)}: roots {[round(p**.5) for p in a]} and +-sqrt of {b}")
    return bool(FAILED)

if __name__ == "__main__":
    sys.exit(main())
