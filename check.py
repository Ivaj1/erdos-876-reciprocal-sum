"""From-scratch checker (Python standard library only).
F = {1,2,4,8} u {23k+1 : k in K},  K = [1,45] u [1369,1405] u U_{c=2..10}[1361c+9,1361c+45]
A = F u {M*2^i : i>=0},  M = 1+sum(F).
Checks that no element of F is a sum of distinct smaller elements of F (exact subset-sum bitmap,
no truncation) and that the exact rational sum of reciprocals exceeds 2.0665."""
import sys, re
from fractions import Fraction
K = list(range(1, 46)) + list(range(1369, 1406))
for c in range(2, 11):
    K += list(range(1361*c + 9, 1361*c + 46))
F = [1, 2, 4, 8] + [23*k + 1 for k in K]
assert F == sorted(set(F)) and len(F) == 419
P, S = 1, 0                      # bit s of P is set iff s is a sum of distinct elements read so far
for a in F:
    assert not (P >> a) & 1, a   # a is not a subset sum of the smaller elements
    P |= P << a
    S += a
assert P.bit_length() - 1 == S
M = S + 1
assert M == 63954760
r = sum(Fraction(1, a) for a in F)
total = r + Fraction(2, M)       # sum over the tail M, 2M, 4M, ... is 2/M
assert r > Fraction(20665, 10000)
print("F sum-free: OK, |F| =", len(F), " max F =", F[-1], " M =", M)
print("sum 1/a over F = %.12f" % float(r))
print("sum 1/a over A = %.12f  > 2.0665" % float(total))
# control: the checker must reject bad sets
def ok(L):
    P = 1
    for a in sorted(L):
        if (P >> a) & 1: return False
        P |= P << a
    return True
assert ok(F) and not ok(F + [23*46 + 1]) and not ok(F + [23*1406 + 1]) and not ok([1, 2, 3])
if len(sys.argv) > 1:            # optional: compare with the list in the Lean file
    t = open(sys.argv[1], encoding="utf8").read()
    L = [int(x) for x in re.search(r"def L : List ℕ := \[(.*?)\]", t, re.S).group(1).split(",")]
    assert L == F; print("Lean list equals F: OK")
