module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Overlap

/-!
# Summed overlap between distinct pieces of a tuple

No multiplier; counts each unordered pair once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ι : Type*} [Fintype ι]

/-- Sum of overlaps over unordered pairs of distinct labels (via polarization). -/
def crossSum (v : FinPlace K) (a : ι → Profile Gal(K/ℚ)) : ℝ :=
  (overlap v (∑ i, a i) (∑ i, a i) - ∑ i, overlap v (a i) (a i)) / 2

structure OverlapRules (v : FinPlace K) : Prop where
  add (a b c) : overlap v (a + b) c = overlap v a c + overlap v b c
  comm (a b) : overlap v a b = overlap v b a
  depth (a b) : ∃ D, 0 ≤ D ∧ DepthBound v a b D
  mono {a b x y D} : a ≤ x → b ≤ y → DepthBound v x y D → DepthBound v a b D

namespace OverlapRules

variable {v : FinPlace K} (h : OverlapRules v)

include h

lemma zero (a) : overlap v 0 a = 0 := by
  have hx := h.add 0 0 a
  rw [zero_add] at hx
  exact add_left_cancel (hx.symm.trans (add_zero _).symm)

lemma diag_add (a b) :
    overlap v (a + b) (a + b) =
      overlap v a a + overlap v b b + 2 * overlap v b a := by
  rw [h.add, h.comm a, h.comm b, h.add, h.add, h.comm a b]
  ring

omit [Fintype ι] in
lemma sum (s : Finset ι) (a : ι → Profile Gal(K/ℚ)) (b) :
    overlap v (∑ i ∈ s, a i) b = ∑ i ∈ s, overlap v (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add, ih]

omit [Fintype ι] in
lemma sum_right (s : Finset ι) (a : ι → Profile Gal(K/ℚ)) (b) :
    overlap v b (∑ i ∈ s, a i) = ∑ i ∈ s, overlap v b (a i) := by
  rw [h.comm, h.sum]
  exact Finset.sum_congr rfl fun _ _ => h.comm ..

lemma crossSum_eq [DecidableEq ι] (a : ι → Profile Gal(K/ℚ)) :
    crossSum v a = (∑ i, ∑ j ∈ Finset.univ.erase i, overlap v (a i) (a j)) / 2 := by
  rw [crossSum, h.sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.sum_right, sub_eq_iff_eq_add]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

lemma crossSum_of_diag_zero (a : ι → Profile Gal(K/ℚ)) (ha : ∀ i, overlap v (a i) (a i) = 0) :
    crossSum v a = (∑ i, ∑ j, overlap v (a i) (a j)) / 2 := by
  simp only [crossSum, h.sum, h.sum_right, ha, Finset.sum_const_zero, sub_zero]

/-- If a tuple is stacked vertically (profile addition), extra terms. -/
lemma crossSum_add (a b : ι → Profile Gal(K/ℚ)) :
    crossSum v (a + b) =
      crossSum v a + crossSum v b +
        (overlap v (∑ i, b i) (∑ i, a i) - ∑ i, overlap v (b i) (a i)) := by
  simp only [crossSum, Pi.add_apply, Finset.sum_add_distrib, h.diag_add, ← Finset.mul_sum]
  ring

end OverlapRules

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
