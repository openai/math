module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform bound in strips

If both tails are bounded pointwise for t>1, can bound the completed
Mellin transform in an appropriate vertical strip, quantitatively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


namespace Lens
open Set Complex MeasureTheory

def shade (x : ℝ) := if 1 < x then x^(-2:ℝ) else 1

def edge := ∫ x in Ioi 0, shade x

lemma edge_nonneg : 0 ≤ edge :=
  integral_nonneg fun x => by
    unfold shade; split
    · exact Real.rpow_nonneg (by linarith) _
    · simp

private lemma shade_int : IntegrableOn shade (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  refine (integrableOn_const (C := 1) (by simp) |>.congr_fun ?_ measurableSet_Ioc).union
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).congr_fun ?_
      measurableSet_Ioi)
  · exact fun _ hx => (_root_.ite_eq_right (not_lt_of_ge hx.2)).symm
  · exact fun _ hx => (_root_.ite_eq_left hx).symm

private lemma right (P : WeakFEPair ℂ) {x : ℝ} (hx : 1 < x) :
    P.f_modif x = P.f x - P.f₀ := by
  simp [WeakFEPair.f_modif,mem_Ioi.mpr hx,notMem_Ioo_of_ge hx.le]

lemma Λ₀_bound (P : WeakFEPair ℂ) {s : ℂ} {A B r : ℝ} (pa : 0 ≤ A) (pb : 0 ≤ B)
    (ha : ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ A * t^(-r))
    (hb : ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ B * t^(-r))
    (hu : s.re + 1 ≤ r) (hv : P.k - s.re + 1 ≤ r) :
    ‖P.Λ₀ s‖ ≤ (A + ‖P.ε‖ * B) * edge := by
  rw [edge,← integral_const_mul]
  refine norm_integral_le_of_norm_le (shade_int.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [norm_smul,norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re,shade]
  rcases lt_trichotomy 1 x with h|rfl|h
  · rw [_root_.ite_eq_left h,right P h]
    refine (mul_le_mul_of_nonneg_left (ha x h.le) (by positivity)).trans ?_
    rw [mul_left_comm _ A,← Real.rpow_add hx]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_le h.le (by linarith)) (by positivity) (by positivity)
  · simp [WeakFEPair.f_modif]; positivity
  · have e := P.hf_modif_FE x⁻¹ (by positivity)
    rw [one_div,inv_inv] at e
    have ht : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr h
    rw [_root_.ite_eq_right h.not_gt,mul_one, e, norm_smul,norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity),
      show P.g_modif x⁻¹ = P.g x⁻¹ - P.g₀ from right P.symm ht]
    refine le_add_of_nonneg_of_le pa ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb _ ht.le) (by positivity)) (by positivity)).trans ?_)
    rw [mul_mul_mul_comm ‖P.ε‖, mul_left_comm _ (‖P.ε‖*B),
      ← Real.rpow_add (by positivity), Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hx.le h.le (by linarith))

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
