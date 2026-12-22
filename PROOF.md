# Erdős problem 876 (part ii): the reciprocal-sum constant exceeds 2.0665

**Definition.** A set A of positive integers is *sum-free* (Erdős) if no a in A is a sum of distinct elements of A
that are smaller than a. Let R be the supremum of sum_{a in A} 1/a over infinite sum-free sets A.

**Theorem.** There is an infinite sum-free A with sum_{a in A} 1/a = 2.066538919... Hence R > 2.0665.

## The set

    K = [1,45]  u  [1369,1405]  u  U_{c=2}^{10} [1361c+9, 1361c+45]        (integer intervals)
    F = {1,2,4,8}  u  {23k+1 : k in K}          |F| = 419, max F = 314066, sum F = 63954759
    M = 1 + sum F = 63954760
    A = F  u  {M, 2M, 4M, 8M, ...}

Note 1369 = 1361+8 and 1405 = 1361+44. Write each k in K uniquely as k = 1361c + d with 0<=c<=10 and
d in [1,45] if c=0,  d in [8,44] if c=1,  d in [9,45] if c>=2.

## F is sum-free

1,2,4 have sum 7 < 8, and 1,2,4,8 is superincreasing, so elements <= 8 are fine. Let x = 23k+1, k in K, and suppose

    23k+1 = e + sum_{i=1}^{j} (23k_i+1),   k_i in K distinct, k_i < k,

where e is the sum of the chosen elements of {1,2,4,8}, so 0 <= e <= 15. Put m = k - sum k_i. Then j+e = 23m+1, so m>=0.
If m=0 then (j,e)=(0,1), giving k=0, or (1,0), giving k=k_1; both impossible. So m>=1 and

    j = 23m+1-e >= 23m-14 >= 9.                                                            (1)

Write k_i = 1361c_i+d_i, k = 1361c+d, C = sum c_i, D = m + sum d_i. Then

    1361(c-C) = D-d.                                                                        (2)

Let n be the number of i with c_i>=1; so n<=C. The other j-n elements are distinct members of [1,45].
As D>=1 and d<=45, (2) gives c>=C.

**Case c=C.** Then D=d.
* n=0 (so C=0=c): D >= (1+...+9)+1 = 46 > 45 >= d.
* n=1: c_i=c for the one element with c_i>=1. Its d_i lies in the same interval of length 37 as d, so d <= d_i+36.
  But j-n>=8, so D >= d_i+(1+...+8)+1 = d_i+37.
* n>=2: d<=45. All n values d_i with c_i>=1 are >=8, and at most one equals 8 (only k=1369 has d=8, c>=1), so they
  sum to >= 9n-1. With T(r)=r(r+1)/2 and r=max(9-n,0), D >= (9n-1)+T(r)+1 = 9n+T(r): 46, 48, 51, 55, 60, 66, 73 for
  n=2,...,8 and >=81 for n>=9. Always D>45.

**Case c>C.** Then c>=1, n<=C<=9, D >= 1361+d. Also j<=45+n<=54, so 23m+1=j+e<=69 and m<=2.
* c=1: C<c gives C=n=0, so D <= (1+...+45)+2 = 1037 < 1361.
* c>=2: d>=9, so D>=1370 is needed. We show D<=1369.
  - n<=7: D <= 1035+45*7+2 = 1352.
  - n=8: since C<=9, at least 7 of the 8 have c_i=1, so distinct d_i<=44; sum of d_i <= (44+...+38)+45 = 332.
    D <= 1035+332+2 = 1369.
  - n=9: C=9, all nine have c_i=1, sum of d_i <= 44+...+36 = 360.
    If m=2, then j<=47, so at most 38 elements have c_i=0, with sum <= 8+...+45 = 1007: D <= 1007+360+2 = 1369.
    If m=1, then j<=24, at most 15 such elements: D <= 15*45+360+1 = 1036.

Every case is contradictory, so F is sum-free.

## A is sum-free, and its reciprocal sum

Elements of F are < M, so only elements of F lie below them. The elements of A below M*2^i have total sum at most
(M-1)+M(2^i-1) < M*2^i, so M*2^i is not a sum of distinct smaller elements. The tail contributes
sum_i 1/(M 2^i) = 2/M. Exact rational arithmetic gives sum_{a in F} 1/a = 2.066538888080... , total 2.066538919352...  QED

## Verification

* `python check.py` : exact subset-sum bitmap of F (no truncation) and exact fractions, standard library only, seconds.
  It does not use the proof above.  `python check.py lean/E876.lean` also checks that the Lean list is F.
* `lean/E876.lean` : Lean 4.37.1 + Mathlib v4.37.1, no sorry, axioms propext, Classical.choice, Quot.sound.
  `exists_sumFree_recip_gt : exists A, A.Infinite /\ IsSubsetSumFree A /\ exists s > 2.0665, HasSum (1/a) s`.
  It checks the bitmap with `decide +kernel` (no native code). `lt_maxRecipSum` gives 2.0665 < maxRecipSum under the
  hypothesis that the set of sums is bounded above (Erdős 1962; not proved in that file).

## What was known

* Erdős 1962: R < 103. Levine-O'Sullivan 1977: 2.035 < R < 4. Abbott 1987 and Zhang 1992: R > 2.064 and R > 2.0649 (MathWorld, "A-Sequence", credits
  both together).
* 2.0654 < R < 3.0752: quoted by Finch, arXiv:2001.00578, section 2.20, from S. C. Yang, J. Math. Res. Exposition 29 (2009) 753-755, and Y.-G. Chen,
  Sci. China Math. 56 (2013) 951-966. R < 2.8570: Yang 2015, as listed by Wikipedia ("Sum-free sequence"). We could not read these papers, so we do
  not know how their sets are built.
* Lean definitions `IsSubsetSumFree`, `maxRecipSum`: google-deepmind/formal-conjectures, 876.lean. A Lean proof of
  2.064 < R < 4 is in ChironTheCentaur/formal-conjectures-proofs; its lower-bound set starts {1,2,4,8} u {24k+1 : k<=55}.
* The skeleton {1,2,4,8} u {qk+1} is therefore not new. New here: the arrangement of further blocks near multiples of
  1361*23, and the bound.
