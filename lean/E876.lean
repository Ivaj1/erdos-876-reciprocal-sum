import Mathlib

/-! Erdős problem 876 (part ii): an infinite subset-sum-free set of positive integers whose
reciprocals sum to more than 2.0665.  `subsetSums` and `IsSubsetSumFree` are copied verbatim (up to the
type `ℕ`) from google-deepmind/formal-conjectures. -/

set_option maxRecDepth 100000

namespace Erdos876

/-- The set of all sums of finite subsets of `A`. -/
def subsetSums (A : Set ℕ) : Set ℕ := {n | ∃ B : Finset ℕ, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- No element is a sum of distinct smaller elements. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

/-- Bitmap check.  `P` has bit `s` set for each sum `s` of a subset of the elements already read;
`p` is the last element read. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | a :: l, P, p => Nat.blt p a && !(P.testBit a) && chk l (P ||| (P <<< a)) a

lemma chk_sound : ∀ (l : List ℕ) (P p : ℕ) (F : Finset ℕ),
    (∀ B ⊆ F, P.testBit (∑ i ∈ B, i) = true) → (∀ x ∈ F, x ≤ p) → chk l P p = true →
    (∀ a ∈ l, p < a) ∧
    ∀ a ∈ l, ∀ B : Finset ℕ, (∀ x ∈ B, (x ∈ F ∨ x ∈ l) ∧ x < a) → a ≠ ∑ i ∈ B, i := by
  intro l
  induction l with
  | nil => intro P p F _ _ _; simp
  | cons a l ih =>
    intro P p F hP hF h
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨⟨hpa, hbit⟩, hrest⟩ := h
    have haF : a ∉ F := fun ha => absurd (hF a ha) (by omega)
    have hP' : ∀ B ⊆ insert a F, (P ||| (P <<< a)).testBit (∑ i ∈ B, i) = true := by
      intro B hB
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases haB : a ∈ B
      · right
        have h1 : ∑ i ∈ B, i = a + ∑ i ∈ B.erase a, i := (Finset.add_sum_erase B _ haB).symm
        have h2 : B.erase a ⊆ F := by
          intro x hx
          rcases Finset.mem_insert.1 (hB (Finset.mem_of_mem_erase hx)) with h | h
          · exact absurd h (Finset.ne_of_mem_erase hx)
          · exact h
        rw [Nat.testBit_shiftLeft, h1]
        simp [hP _ h2]
      · left
        refine hP B fun x hx => ?_
        rcases Finset.mem_insert.1 (hB hx) with h | h
        · exact absurd (h ▸ hx) haB
        · exact h
    have hF' : ∀ x ∈ insert a F, x ≤ a := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · exact h.le
      · exact (hF x h).trans hpa.le
    obtain ⟨h1, h2⟩ := ih _ a (insert a F) hP' hF' hrest
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hpa
      · exact hpa.trans (h1 b hb)
    · intro b hb B hB
      rcases List.mem_cons.1 hb with rfl | hb
      · intro heq
        have : B ⊆ F := by
          intro x hx
          obtain ⟨h, hlt⟩ := hB x hx
          rcases h with h | h
          · exact h
          · rcases List.mem_cons.1 h with rfl | h
            · omega
            · exact absurd (h1 x h) (by omega)
        have h3 := hP B this
        rw [← heq, hbit] at h3
        exact absurd h3 (by simp)
      · refine h2 b hb B fun x hx => ?_
        obtain ⟨h, hlt⟩ := hB x hx
        refine ⟨?_, hlt⟩
        rcases h with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr h

/-- The finite part. -/
def L : List ℕ := [1, 2, 4, 8, 24, 47, 70, 93, 116, 139, 162, 185, 208, 231, 254, 277, 300, 323, 346, 369, 392,
  415, 438, 461, 484, 507, 530, 553, 576, 599, 622, 645, 668, 691, 714, 737, 760, 783, 806, 829,
  852, 875, 898, 921, 944, 967, 990, 1013, 1036, 31488, 31511, 31534, 31557, 31580, 31603, 31626,
  31649, 31672, 31695, 31718, 31741, 31764, 31787, 31810, 31833, 31856, 31879, 31902, 31925,
  31948, 31971, 31994, 32017, 32040, 32063, 32086, 32109, 32132, 32155, 32178, 32201, 32224,
  32247, 32270, 32293, 32316, 62814, 62837, 62860, 62883, 62906, 62929, 62952, 62975, 62998,
  63021, 63044, 63067, 63090, 63113, 63136, 63159, 63182, 63205, 63228, 63251, 63274, 63297,
  63320, 63343, 63366, 63389, 63412, 63435, 63458, 63481, 63504, 63527, 63550, 63573, 63596,
  63619, 63642, 94117, 94140, 94163, 94186, 94209, 94232, 94255, 94278, 94301, 94324, 94347,
  94370, 94393, 94416, 94439, 94462, 94485, 94508, 94531, 94554, 94577, 94600, 94623, 94646,
  94669, 94692, 94715, 94738, 94761, 94784, 94807, 94830, 94853, 94876, 94899, 94922, 94945,
  125420, 125443, 125466, 125489, 125512, 125535, 125558, 125581, 125604, 125627, 125650, 125673,
  125696, 125719, 125742, 125765, 125788, 125811, 125834, 125857, 125880, 125903, 125926, 125949,
  125972, 125995, 126018, 126041, 126064, 126087, 126110, 126133, 126156, 126179, 126202, 126225,
  126248, 156723, 156746, 156769, 156792, 156815, 156838, 156861, 156884, 156907, 156930, 156953,
  156976, 156999, 157022, 157045, 157068, 157091, 157114, 157137, 157160, 157183, 157206, 157229,
  157252, 157275, 157298, 157321, 157344, 157367, 157390, 157413, 157436, 157459, 157482, 157505,
  157528, 157551, 188026, 188049, 188072, 188095, 188118, 188141, 188164, 188187, 188210, 188233,
  188256, 188279, 188302, 188325, 188348, 188371, 188394, 188417, 188440, 188463, 188486, 188509,
  188532, 188555, 188578, 188601, 188624, 188647, 188670, 188693, 188716, 188739, 188762, 188785,
  188808, 188831, 188854, 219329, 219352, 219375, 219398, 219421, 219444, 219467, 219490, 219513,
  219536, 219559, 219582, 219605, 219628, 219651, 219674, 219697, 219720, 219743, 219766, 219789,
  219812, 219835, 219858, 219881, 219904, 219927, 219950, 219973, 219996, 220019, 220042, 220065,
  220088, 220111, 220134, 220157, 250632, 250655, 250678, 250701, 250724, 250747, 250770, 250793,
  250816, 250839, 250862, 250885, 250908, 250931, 250954, 250977, 251000, 251023, 251046, 251069,
  251092, 251115, 251138, 251161, 251184, 251207, 251230, 251253, 251276, 251299, 251322, 251345,
  251368, 251391, 251414, 251437, 251460, 281935, 281958, 281981, 282004, 282027, 282050, 282073,
  282096, 282119, 282142, 282165, 282188, 282211, 282234, 282257, 282280, 282303, 282326, 282349,
  282372, 282395, 282418, 282441, 282464, 282487, 282510, 282533, 282556, 282579, 282602, 282625,
  282648, 282671, 282694, 282717, 282740, 282763, 313238, 313261, 313284, 313307, 313330, 313353,
  313376, 313399, 313422, 313445, 313468, 313491, 313514, 313537, 313560, 313583, 313606, 313629,
  313652, 313675, 313698, 313721, 313744, 313767, 313790, 313813, 313836, 313859, 313882, 313905,
  313928, 313951, 313974, 313997, 314020, 314043, 314066]

lemma L_chk : chk L 1 0 = true := by decide +kernel

/-- `M` is one more than the sum of `L`. -/
def M : ℕ := 63954760

lemma L_sum : L.foldr (· + ·) 0 + 1 = M := by decide +kernel

lemma L_recip : 2066500000000000 < (L.map fun a => 10 ^ 15 / a).foldr (· + ·) 0 := by decide +kernel

lemma L_nodup : L.Nodup := by
  have h : L.Pairwise (· < ·) := by
    have : ∀ (l : List ℕ) (P p : ℕ), chk l P p = true → (p :: l).Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intros; simp
      | cons a l ih =>
        intro P p h
        simp only [chk, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
        have h2 := ih _ _ h.2
        refine List.pairwise_cons.2 ⟨?_, h2⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h.1.1
        · exact h.1.1.trans ((List.pairwise_cons.1 h2).1 b hb)
    exact (List.pairwise_cons.1 (this L 1 0 L_chk)).2
  exact h.imp fun h => ne_of_lt h

/-- The infinite set: `L` followed by `M, 2M, 4M, …`. -/
def A : Set ℕ := ↑L.toFinset ∪ Set.range fun i : ℕ => M * 2 ^ i

lemma sum_L_finset : ∑ a ∈ L.toFinset, a + 1 = M := by
  have h : ∑ a ∈ L.toFinset, a = (L.map fun a => a).sum := List.sum_toFinset (fun a => a) L_nodup
  rw [h, ← L_sum, List.map_id']
  rfl

lemma lt_M {a : ℕ} (ha : a ∈ L.toFinset) : a < M := by
  have := Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) ha
  have h := sum_L_finset
  omega

lemma M_pos : 0 < M := by unfold M; norm_num

lemma tail_sum (i : ℕ) : ∑ j ∈ Finset.range i, M * 2 ^ j + M = M * 2 ^ i := by
  induction i with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ, ← mul_assoc]; omega

theorem A_free : IsSubsetSumFree A := by
  obtain ⟨hpos, hfree⟩ := chk_sound L 1 0 ∅
    (by intro B hB; rw [Finset.subset_empty.1 hB]; decide) (by simp) L_chk
  rintro a (ha | ⟨i, rfl⟩)
  · have haL : a ∈ L := by simpa using ha
    refine ⟨hpos a haL, ?_⟩
    rintro ⟨B, hB, heq⟩
    refine hfree a haL B (fun x hx => ?_) heq
    obtain ⟨hxA, hlt⟩ := hB hx
    refine ⟨Or.inr ?_, hlt⟩
    rcases hxA with h | ⟨j, rfl⟩
    · simpa using h
    · have h1 := lt_M (Finset.mem_coe.1 ha)
      have h2 : M ≤ M * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      have h3 : M * 2 ^ j < a := hlt
      omega
  · refine ⟨Nat.mul_pos M_pos (by positivity), ?_⟩
    rintro ⟨B, hB, heq⟩
    have hsub : B ⊆ L.toFinset ∪ (Finset.range i).image fun j => M * 2 ^ j := by
      intro x hx
      obtain ⟨hxA, hlt⟩ := hB hx
      rcases hxA with h | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_coe.1 h)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
        have h3 : M * 2 ^ j < M * 2 ^ i := hlt
        have h4 := (Nat.mul_lt_mul_left M_pos).1 h3
        exact Finset.mem_range.2 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h4)
    have h1 : ∑ x ∈ B, x ≤ ∑ x ∈ L.toFinset ∪ (Finset.range i).image (fun j => M * 2 ^ j), x :=
      Finset.sum_le_sum_of_subset hsub
    have h2 : ∑ x ∈ L.toFinset ∪ (Finset.range i).image (fun j => M * 2 ^ j), x
        ≤ ∑ x ∈ L.toFinset, x + ∑ x ∈ (Finset.range i).image (fun j => M * 2 ^ j), x := by
      rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
    have h3 : ∑ x ∈ (Finset.range i).image (fun j => M * 2 ^ j), x
        ≤ ∑ j ∈ Finset.range i, M * 2 ^ j :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    have h4 := tail_sum i
    have h5 := sum_L_finset
    simp only at heq
    omega

lemma injTail : Function.Injective fun i : ℕ => M * 2 ^ i := by
  intro i j h
  exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left M_pos h)

theorem A_infinite : A.Infinite :=
  (Set.infinite_range_of_injective injTail).mono Set.subset_union_right

lemma recip_L : (2.0665 : ℝ) < ∑ a ∈ L.toFinset, (1 : ℝ) / a := by
  have key : ∀ l : List ℕ, (((l.map fun a => 10 ^ 15 / a).foldr (· + ·) 0 : ℕ) : ℝ)
      ≤ 10 ^ 15 * (l.map fun a : ℕ => (1 : ℝ) / a).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      push_cast
      have : ((10 ^ 15 / a : ℕ) : ℝ) ≤ 10 ^ 15 * ((1 : ℝ) / a) := by
        have := @Nat.cast_div_le ℝ _ _ _ (10 ^ 15) a
        push_cast at this ⊢
        linarith [this, mul_one_div ((10 : ℝ) ^ 15) (a : ℝ)]
      push_cast at this ih ⊢
      linarith
  rw [List.sum_toFinset _ L_nodup]
  have h1 := key L
  have h2 : ((2066500000000000 : ℕ) : ℝ) < (((L.map fun a => 10 ^ 15 / a).foldr (· + ·) 0 : ℕ) : ℝ) := by
    exact_mod_cast L_recip
  have h3 := h2.trans_le h1
  norm_num at h3
  norm_num
  linarith

/-- **Main theorem.** -/
theorem exists_sumFree_recip_gt :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      ∃ s : ℝ, 2.0665 < s ∧ HasSum (fun a : A => (1 : ℝ) / (a : ℕ)) s := by
  refine ⟨A, A_infinite, A_free, ?_⟩
  have hf : HasSum ((fun a : ℕ => (1 : ℝ) / a) ∘ ((↑) : (↑L.toFinset : Set ℕ) → ℕ))
      (∑ a ∈ L.toFinset, (1 : ℝ) / a) := Finset.hasSum L.toFinset _
  have hgeo : HasSum (fun i : ℕ => (1 : ℝ) / M * (1 / 2) ^ i) ((1 : ℝ) / M * 2) :=
    hasSum_geometric_two.mul_left _
  have ht : HasSum ((fun a : ℕ => (1 : ℝ) / a) ∘
      ((↑) : (Set.range fun i : ℕ => M * 2 ^ i) → ℕ)) ((1 : ℝ) / M * 2) := by
    rw [← (Equiv.ofInjective _ injTail).hasSum_iff]
    convert hgeo using 1
    funext i
    simp [Function.comp, Equiv.ofInjective]
    ring
  have hdis : Disjoint (↑L.toFinset : Set ℕ) (Set.range fun i : ℕ => M * 2 ^ i) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨i, rfl⟩
    have h1 := lt_M (Finset.mem_coe.1 ha)
    have h2 : M ≤ M * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : M ≤ (fun i : ℕ => M * 2 ^ i) i := h2
    exact absurd h1 (not_lt.2 h3)
  refine ⟨_, ?_, hf.add_disjoint hdis ht⟩
  have h1 := recip_L
  have h2 : (0 : ℝ) ≤ (1 : ℝ) / M * 2 := by positivity
  linarith

/-- `maxRecipSum` as in formal-conjectures. -/
noncomputable def maxRecipSum : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}

/-- The bound for the supremum; boundedness (Erdős 1962) is a hypothesis here, not proved. -/
theorem lt_maxRecipSum
    (hb : BddAbove {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}) :
    2.0665 < maxRecipSum := by
  obtain ⟨A, h1, h2, s, hs, h3⟩ := exists_sumFree_recip_gt
  exact hs.trans_le (le_csSup hb ⟨A, h1, h2, h3⟩)

end Erdos876

#print axioms Erdos876.lt_maxRecipSum
#print axioms Erdos876.exists_sumFree_recip_gt
