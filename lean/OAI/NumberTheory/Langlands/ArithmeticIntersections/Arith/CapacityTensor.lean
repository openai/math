module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Capacity of a tensor product with a bundle
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith)

section
variable [Coherent R]

theorem capacity_tensor_ge (w v : ℝ) (X Y : R.C) [IsBundle X] :
    R.rk X * R.capacity v Y ≤
      R.capacity (w+v) (X ⊗ₒ Y) + max (-R.chi w X) 0 * R.rk Y := by
  rcases (R.rk_nonneg X).eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact add_nonneg (R.capacity_nonneg ..) (mul_nonneg (le_max_right ..) (R.rk_nonneg _))
  rw [← le_div_iff₀' h]
  refine R.capacity_le fun S => (le_div_iff₀' h).mpr ?_
  have hs : (aid X ⊗ₐ S.incl).Monic := (R.exact_left X).map_monic S.incl_monic
  have hr : R.rk S.obj ≤ R.rk Y := by
    rw [R.rk_exact S.short]; exact le_add_of_nonneg_right (R.rk_nonneg _)
  apply le_trans _ (add_le_add (R.monic_le_capacity (w+v) hs)
    (mul_le_mul (le_max_left _ _) hr (R.rk_nonneg _) (le_max_right _ _)))
  simp only [chi, deg_tensor, rk_tensor]
  exact le_of_eq (by ring)

variable {R} in
theorem NeutralObj.capacity {X : R.C} (h : NeutralObj X) (w : ℝ) :
    R.capacity w X = max w 0 * R.rk X := by
  apply le_antisymm
  · refine R.capacity_le fun S => ?_
    have hr : R.rk S.obj ≤ R.rk X := by
      rw [R.rk_exact S.short]; exact le_add_of_nonneg_right (R.rk_nonneg _)
    simpa [chi] using add_le_add (h.nonpos S)
      (mul_le_mul (le_max_left w 0) hr (R.rk_nonneg _) (le_max_right _ _))
  rcases le_total w 0 with hw|hw
  · rw [max_eq_right hw, zero_mul]; exact R.capacity_nonneg ..
  · rw [max_eq_left hw]
    simpa [chi, h.deg] using R.chi_le_capacity w X

end

variable [Compatible R] [DeviationAPI]

private theorem cap_tensor_bundle (w v : ℝ) (X Y : R.C) [IsBundle X] [IsBundle Y] :
    R.capacity (w+v) (X ⊗ₒ Y) ≤ R.capacity w X * R.rk Y + R.rk X * R.capacity v Y := by
  let A := Bundle.of X
  let B := Bundle.of Y
  change R.capacity _ (A.tensor B).obj ≤ R.capacity _ A.obj * _ + _ * R.capacity _ B.obj
  rw [Bundle.capacity_eq_dPlus, Bundle.capacity_eq_dPlus, Bundle.capacity_eq_dPlus, mul_comm,
    neg_add]
  exact A.dPlus_tensor_le B ..

theorem capacity_tensor_le (w v : ℝ) (X Y : R.C) [IsBundle X] :
    R.capacity (w+v) (X ⊗ₒ Y) ≤ R.capacity w X * R.rk Y + R.rk X * R.capacity v Y := by
  let S := R.tors Y
  have h : ShortExactA (aid X ⊗ₐ S.incl) (aid X ⊗ₐ S.proj) := R.exact_left X S.short
  rw [R.capacity_torsion_short _ h, R.capacity_torsion_short _ S.short, R.deg_tensor,
    R.rk_exact S.short, IsTorsion.rk_eq S.obj]
  apply le_trans (add_le_add le_rfl (cap_tensor_bundle R w v X S.quot))
  exact le_of_eq (by ring)

theorem capacity_tensor_le_right (w v : ℝ) (X Y : R.C) [IsBundle Y] :
    R.capacity (w+v) (X ⊗ₒ Y) ≤ R.capacity w X * R.rk Y + R.rk X * R.capacity v Y := by
  rw [R.capacity_iso _ (tBraid X Y), add_comm w]
  apply le_trans (R.capacity_tensor_le v w Y X)
  exact le_of_eq (by ring)

theorem capacity_tensor_of_flat {w : ℝ} {X : R.C} [IsBundle X] (hc : R.capacity w X = 0)
    (hd : R.chi w X = 0) (v : ℝ) (Y : R.C) :
    R.capacity (w+v) (X ⊗ₒ Y) = R.rk X * R.capacity v Y := by
  apply le_antisymm
  · simpa [hc] using R.capacity_tensor_le w v X Y
  · simpa [hd] using R.capacity_tensor_ge w v X Y

variable {R}

theorem NeutralObj.capacity_tensor {X : R.C} (h : NeutralObj X) (w : ℝ) (Y : R.C) :
    R.capacity w (X ⊗ₒ Y) = R.rk X * R.capacity w Y := by
  have := h.isBundle
  have hc : R.capacity 0 X = 0 := by simp [h.capacity]
  have hd : R.chi 0 X = 0 := by simp [chi, h.deg]
  simpa only [zero_add] using R.capacity_tensor_of_flat hc hd w Y

theorem NeutralObj.capacity_tensor_left {Y : R.C} (h : NeutralObj Y) (w : ℝ) (X : R.C) :
    R.capacity w (X ⊗ₒ Y) = R.capacity w X * R.rk Y := by
  rw [R.capacity_iso _ (tBraid X Y), h.capacity_tensor, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
