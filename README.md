# Erdős Problem 876 (second question): the reciprocal sum of a sum-free sequence can exceed 2.0665

> **Correction, 22 December 2026: superseded.** Puniru (github.com/Puniru01/erdos-876-note, 13 December 2026) proves 2.0666815 < R ≤ 2.1997377 with an explicit sequence. We learned of it after publishing.
> The bound below is weaker; what remains here is a Lean verification that a set with sum greater than 2.0665 exists.

A set A of positive integers is *sum-free* here if no element is a sum of distinct smaller elements of A. Erdős asked for the maximum R of Σ 1/a over infinite sum-free sets.

**Theorem.** R > 2.0665. An explicit infinite sum-free set has Σ 1/a = 2.066538919….

The best lower bound that we found before is 2.0654 (quoted by Finch, arXiv:2001.00578, section 2.20, from papers of S. C. Yang 2009 and Y.-G. Chen 2013, which we could not read; earlier Abbott 1987 and Zhang 1992: 2.064 and 2.0649). The best upper bound that we found is 2.8570 (Yang 2015, listed by Wikipedia; not checked by us). This is a **partial result**: R is not determined. The question about gaps, the first part of Problem 876, is not touched.

- [PROOF.md](PROOF.md): the set (419 numbers and then a geometric progression), a proof by hand, and what was known.
- `python check.py` (standard library, a few seconds): exact check of all subset sums and of the reciprocal sum. `python check.py lean/E876.lean` also compares the list in the Lean file.
- `lean/`: Lean 4 proof that the set exists: infinite, sum-free, with a convergent reciprocal sum larger than 2.0665 (`exists_sumFree_recip_gt`, no hypothesis). For the supremum R as defined in Formal Conjectures, `lt_maxRecipSum` gives 2.0665 < R given that the sums are bounded, which Erdős proved in 1962. Lean 4.37.1, Mathlib v4.37.1, no `sorry`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
