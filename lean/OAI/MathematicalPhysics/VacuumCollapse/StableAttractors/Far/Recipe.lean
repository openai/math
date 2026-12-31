module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Words

/-! # Reading the input cost of a word

* `Recipe.WF.requires_row`: a word in input labels projecting to an
  output harmonic (nonzero) must include all leaves of some contributing
  row (Beam.5).
* `Recipe.WF.row_single`: classifies the single-slot classes reachable
  from inputs of one row (under uniform arity).

For the first: in sum combinatorics, expand a kernel element into rows;
the coefficient of a row in this expansion can be read at *any* of its
input slots, giving a cost in full rows. In split combinatorics input words
are already canonical. For the second we use the crew closure and local
formula developed in `Words`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Recipe

set_option autoImplicit false

open Finset

variable {c : Recipe} {ins outs : Finset Addr} {w z : Word}
variable {a i : Addr} {n : ℤ}

lemma kernel_eq (he : c.proj w = 0) :
    w = ∑ i ∈ c.keys, c.coeff w i • (c.row i).rel :=
  sub_eq_zero.mp he

namespace WF

variable (h : c.WF ins outs)
include h

lemma split_on_ins (hs : c.isSum = false) (hw : w.support ⊆ ins) : c.proj w = w := by
  apply c.proj_of_pivot_zero
  intro i hi
  rw [pivot, ite_eq_right (by simp [hs])]
  exact support_subset_iff.mp hw _ (disjoint_right.mp h.disjoint (h.row i hi).out_mem)

lemma proj_inj_split (hs : c.isSum = false) (hw : w.support ⊆ ins) (hz : z.support ⊆ ins)
    (he : c.proj w = c.proj z) : w = z := by
  rwa [h.split_on_ins hs hw, h.split_on_ins hs hz] at he

lemma proj_row (hi : i ∈ c.keys) (n : ℤ) :
    c.proj (n • (c.row i).leaves) = c.proj (single (c.row i).out n) := by
  rw [proj_zsmul, h.proj_leaves hi, ← proj_single]

lemma support_inputs (hi : i ∈ c.keys) :
    (n • (c.row i).leaves).support ⊆ ins :=
  support_zsmul ((c.row i).support_leaves_subset.trans (h.row i hi).inputs_subset)

/-! ## Covering a row -/

lemma kernel_out (he : c.proj w = 0) (ha : a ∈ outs) :
    ∑ i ∈ c.keys.filter (fun i => (c.row i).out = a), c.coeff w i = -w a := by
  conv_rhs => rw [kernel_eq he]
  rw [Finsupp.finsetSum_apply, ← sum_neg_distrib, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [Finsupp.smul_apply, h.rel_out hi ha, smul_neg, neg_neg, Finsupp.single_apply]
  split <;> simp

lemma kernel_leaf (hs : c.isSum = true) (he : c.proj w = 0)
    (hi : i ∈ c.keys) (p : Fin (c.row i).n) :
    w ((c.row i).leaf p) = c.coeff w i * sign p := by
  conv_lhs => rw [kernel_eq he]
  rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem i hi]
  · rw [Finsupp.smul_apply, h.rel_leaf hi, smul_eq_mul]
  intro j hj ne
  rw [Finsupp.smul_apply, h.rel_in hj ((h.row i hi).in_mem p), Row.leaves_of_not_mem, smul_zero]
  exact fun hx => ne (h.sum_unique hs hj hi hx ((c.row i).leaf_mem p))

/-- The kernel expansion must involve a row for that output. At this row:
for split, match the target against the (unique) input representative;
for sum, read off the nonzero coefficient at each leaf. -/
lemma requires_row (hw : w.support ⊆ ins) (ha : a ∈ outs) (hn : n ≠ 0)
    (he : c.proj w = c.proj (single a n)) :
    ∃ i ∈ c.keys, (c.row i).out = a ∧ (c.row i).inputs ⊆ w.support := by
  let z := w - single a n
  have hz : c.proj z = 0 := by rw [proj_sub, he, sub_self]
  have ez : -z a = n := by
    unfold z
    rw [Finsupp.sub_apply, support_subset_iff.mp hw a (disjoint_right.mp h.disjoint ha),
      Finsupp.single_eq_same, zero_sub, neg_neg]
  obtain ⟨i, hit, mi⟩ :=
    exists_ne_zero_of_sum_ne_zero ((h.kernel_out hz ha).trans_ne (ez.trans_ne hn))
  obtain ⟨hi, ei⟩ := mem_filter.mp hit
  refine ⟨i, hi, ei, ?_⟩
  cases hs : c.isSum
  · rw [← ei, ← h.proj_row hi] at he
    rw [h.proj_inj_split hs hw (h.support_inputs hi) he,
      Finsupp.support_smul_eq hn, (h.row i hi).support_leaves]
  · intro b hb
    obtain ⟨p, rfl⟩ := ((c.row i).mem_inputs _).mp hb
    have e := h.kernel_leaf hs hz hi p
    have ne := h.in_ne_out ((h.row i hi).in_mem p) ha
    simp only [z, Finsupp.sub_apply, Finsupp.single_eq_of_ne ne, sub_zero] at e
    rw [Finsupp.mem_support_iff, e]
    exact mul_ne_zero mi (sign_ne _)

/-! ## Localizing to one row -/

/-- On words in input slots where at most one pivot is active: no kernel
since a multiple of one row would show at the output. -/
lemma proj_inj_on (hi : i ∈ c.keys)
    {S : Finset Addr} (hS : S ⊆ ins)
    (only : ∀ j ∈ c.keys, c.pivot j ∈ S → j = i)
    (hw : w.support ⊆ S) (hz : z.support ⊆ S) (he : c.proj w = c.proj z) :
    w = z := by
  let u := w - z
  have hu : u.support ⊆ S := support_sub hw hz
  have e : c.proj u = 0 := by rw [proj_sub, he, sub_self]
  rw [c.proj_local hi (fun j hj ha => only j hj (hu ha)), sub_eq_zero] at e
  have ho := (h.row i hi).out_mem
  have ec := support_subset_iff.mp (hu.trans hS) _ (disjoint_right.mp h.disjoint ho)
  rw [e, Finsupp.smul_apply, h.rel_out hi ho, Finsupp.single_eq_same, smul_neg,
    smul_eq_mul, mul_one, neg_eq_zero] at ec
  rw [ec, zero_smul] at e
  exact sub_eq_zero.mp e

lemma proj_inj_row (hi : i ∈ c.keys)
    (hw : w.support ⊆ (c.row i).inputs)
    (hz : z.support ⊆ (c.row i).inputs)
    (he : c.proj w = c.proj z) : w = z :=
  h.proj_inj_on hi (h.row i hi).inputs_subset
    (fun _ hj ha => h.crew_pivot hj hi ((c.row i).inputs_crew ha)) hw hz he

lemma aim_row (hi : i ∈ c.keys) (hw : w.support ⊆ (c.row i).inputs)
    (he : c.proj w = c.proj (single (c.row i).out n)) :
    w = n • (c.row i).leaves :=
  h.proj_inj_row hi hw (support_zsmul (c.row i).support_leaves_subset)
    (he.trans (h.proj_row hi n).symm)

lemma aim_only (hi : i ∈ c.keys) (only : ∀ j ∈ c.keys, c.row j = c.row i)
    (hw : w.support ⊆ ins) (he : c.proj w = c.proj (single (c.row i).out n)) :
    w = n • (c.row i).leaves := by
  have unique (j) (hj : j ∈ c.keys) : j = i :=
    h.crew_pivot hj hi (by rw [← only j hj]; exact h.pivot_mem_crew hj)
  rw [← h.proj_row hi] at he
  exact h.proj_inj_on hi Subset.rfl (fun j hj _ => unique j hj) hw (h.support_inputs hi) he

lemma row_single (hu : c.Uniform)
    (hi : i ∈ c.keys) (hw : w.support ⊆ (c.row i).inputs)
    (hn : n ≠ 0) (he : c.proj w = c.proj (single a n)) :
    (a ∈ (c.row i).inputs ∧ w = single a n) ∨
    (a = (c.row i).out ∧ w = n • (c.row i).leaves) := by
  have slot := h.single_crew hu hi (hw.trans (c.row i).inputs_crew) hn he
  rcases mem_insert.mp slot with rfl | ha
  · exact Or.inr ⟨rfl, h.aim_row hi hw he⟩
  · exact Or.inl ⟨ha, h.proj_inj_row hi hw (support_single ha) he⟩

lemma mixed_proper (hu : c.Uniform)
    (hi : i ∈ c.keys) (hw : w.support ⊂ (c.row i).inputs)
    (ht : 2 ≤ w.support.card) : c.Mixed w := by
  intro a n he
  by_cases hn : n = 0
  · rw [hn, Finsupp.single_zero] at he
    rw [h.proj_inj_row hi hw.1 (support_zero _) he] at ht
    simp at ht
  rcases h.row_single hu hi hw.1 hn he with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp [hn] at ht
  · apply hw.2
    rw [Finsupp.support_smul_eq hn, (h.row i hi).support_leaves]

end WF

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Recipe
