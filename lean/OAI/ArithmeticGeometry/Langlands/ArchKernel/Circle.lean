module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Angular Fourier coefficients of the singular sheet
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open MeasureTheory.Langlands

open Complex _root_.MeasureTheory
open scoped ComplexConjugate Real

local notation "σ" => haarProb Circle

lemma integral_zpow (m : ℤ) :
    ∫ u : Circle, (u : ℂ) ^ m ∂σ = if m = 0 then 1 else 0 := by
  split
  · rename_i hm; simp [hm]
  rename_i hm
  let z := Circle.exp (π / (m : ℝ))
  have h : (z : ℂ) ^ m = -1 := by
    simp only [z, Circle.coe_exp, ofReal_div, ofReal_intCast, ← exp_int_mul]
    rw [show (m : ℂ) * ((π : ℂ) / m * I) = π * I by field_simp]
    exact exp_pi_mul_I
  have he := integral_mul_left_eq_self (μ := σ) (fun u : Circle ↦ (u : ℂ) ^ m) z
  simp only [Circle.coe_mul, mul_zpow, h, neg_one_mul, integral_neg] at he
  linear_combination -he / 2

private lemma one_ne {r : ℂ} (hr : ‖r‖ < 1) (u : Circle) : 1 - r * (u : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ hr.ne (by simpa using congrArg norm h.symm))

private lemma resolvent {r : ℂ} (hr : ‖r‖ < 1) (m : ℤ) :
    ∫ u : Circle, (u : ℂ)^m / (1 - r * u) ∂σ =
      if m ≤ 0 then r^m.natAbs else 0 := by
  have he (u : Circle) :
      (u : ℂ)^m / (1 - r * u) = ∑' n : ℕ, (u : ℂ)^m * (r * u)^n := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one, div_eq_mul_inv]
    simpa using hr
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm]
  · have he' (u : Circle) (n : ℕ) :
        (u : ℂ)^m * (r * u)^n = r^n * (u : ℂ)^(m + n) := by
      rw [zpow_add₀ u.coe_ne_zero, zpow_natCast, mul_pow]
      ring
    simp_rw [he', integral_const_mul, integral_zpow]
    rw [tsum_eq_single m.natAbs]
    · split_ifs <;> first | omega | simp
    intro n hn
    rw [ite_eq_right (by omega), mul_zero]
  · intro n
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop (disch := simp)
  · simpa using (summable_geometric_of_lt_one (norm_nonneg _) hr)

private lemma den_sq (r : ℝ) (u : Circle) :
    (‖(1 : ℂ) - r * (u : ℂ)‖ : ℂ)^2 =
      (1 - r * (u : ℂ)) * (1 - r * (u⁻¹ : Circle)) := by
  rw [← mul_conj', Circle.coe_inv_eq_conj, map_sub, map_mul, map_one, conj_ofReal]

lemma angular {r : ℝ} (hr : |r| < 1) (m : ℤ) :
    ∫ u : Circle, (u : ℂ)^m / (‖(1 : ℂ) - r * (u : ℂ)‖ : ℂ)^2 ∂σ =
      (r : ℂ)^m.natAbs / (1 - (r : ℂ)^2) := by
  have h0 : (1 : ℂ) - (r : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < 1 - r^2 by nlinarith [sq_abs r, abs_nonneg r]).ne'
  have hr' : ‖(r : ℂ)‖ < 1 := by simpa using hr
  let a (k : ℤ) (u : Circle) : ℂ := (u : ℂ)^k / (1 - r * (u : ℂ))
  have ha (k) : Continuous (a k) := by
    apply Continuous.div _ _ (one_ne hr')
    · fun_prop (disch := simp)
    · fun_prop
  have hb (u : Circle) :
      (u : ℂ)^m / (‖(1 : ℂ) - r * (u : ℂ)‖ : ℂ)^2 * (1 - (r : ℂ)^2) =
        a m u + a (-m) u⁻¹ - (u : ℂ)^m := by
    rw [den_sq]
    unfold a
    rw [show ((u⁻¹ : Circle) : ℂ)^(-m) = (u : ℂ)^m by simp]
    have h := one_ne hr' u
    have h' := one_ne hr' u⁻¹
    field_simp
    rw [Circle.coe_inv]
    field_simp
    ring
  have hi {f : Circle → ℂ} (hf : Continuous f) : Integrable f σ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eq_div_iff h0, ← integral_mul_const]
  simp_rw [hb]
  rw [integral_sub, integral_add, integral_zpow, integral_inv_eq_self]
  · rw [resolvent hr', resolvent hr']
    rcases lt_trichotomy m 0 with h | h | h
    · simp [h.le, not_le.mpr h, h.ne]
    · simp [h]
    · simp [h.le, not_le.mpr h, h.ne']
  · exact hi (ha m)
  · exact hi ((ha (-m)).comp continuous_inv)
  · exact hi ((ha m).add ((ha (-m)).comp continuous_inv))
  · apply hi; fun_prop (disch := simp)

lemma plusDensity_inv (x : ℝ) (u : Circle) : plusDensity x u⁻¹ = plusDensity x u := by
  have h : 1 - Real.exp (-x / 2) * ((u⁻¹ : Circle) : ℂ) =
      conj (1 - Real.exp (-x / 2) * (u : ℂ)) := by
    rw [Circle.coe_inv_eq_conj, map_sub, map_mul, map_one, conj_ofReal]
  rw [plusDensity, plusDensity, h, norm_conj]

lemma plusDensity_neg (x : ℝ) (u : Circle) : plusDensity (-x) u = plusDensity x u := by
  rw [← plusDensity_inv x, plusDensity, plusDensity]
  rw [neg_neg, neg_div, Real.exp_neg]
  have he : (1 : ℂ) - Real.exp (x / 2) * u =
      (-Real.exp (x / 2) * (u : ℂ)) *
        (1 - ↑((Real.exp (x / 2))⁻¹) * (u⁻¹ : Circle)) := by
    rw [Circle.coe_inv, ofReal_inv]
    have : (Real.exp (x / 2) : ℂ) ≠ 0 := by simp
    field_simp
    ring
  rw [he, norm_mul, norm_mul, norm_neg, Circle.norm_coe, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← div_div]
  congr 1
  field_simp

lemma minusDensity_neg (x : ℝ) : minusDensity (-x) = minusDensity x := by
  unfold minusDensity
  rw [neg_neg, neg_div, Real.exp_neg, Real.exp_neg]
  field_simp
  have : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add, add_halves]
  rw [← this]; ring

lemma plusDensity_abs (x : ℝ) (u : Circle) : plusDensity |x| u = plusDensity x u := by
  rcases abs_choice x with he|he <;> simp [he, plusDensity_neg]

lemma minusDensity_abs (x : ℝ) : minusDensity |x| = minusDensity x := by
  rcases abs_choice x with he|he <;> simp [he, minusDensity_neg]

lemma continuous_plusDensity {x : ℝ} (hx : x ≠ 0) : Continuous (plusDensity x) := by
  have hr : ‖(Real.exp (-|x| / 2) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith [abs_pos.mpr hx]
  rw [← show plusDensity |x| = plusDensity x from funext (plusDensity_abs x)]
  unfold plusDensity
  apply Continuous.div continuous_const (by fun_prop)
  intro u
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (one_ne hr u))

lemma moment {x : ℝ} (hx : x ≠ 0) (m : ℤ) :
    ∫ u : Circle, (plusDensity x u : ℂ) * (u : ℂ)^m ∂σ =
      ↑(Real.exp (-|x| / 2) * Real.exp (-|x| / 2)^m.natAbs / (1 - Real.exp (-|x|))) := by
  rw [← show plusDensity |x| = plusDensity x from funext (plusDensity_abs x)]
  let r := Real.exp (-|x| / 2)
  have he : Real.exp (-|x|) = r ^ 2 := by
    unfold r; rw [pow_two, ← Real.exp_add, add_halves]
  have hr : |r| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith [abs_pos.mpr hx]
  rw [he, ofReal_div, ofReal_mul, ofReal_pow, ofReal_sub, ofReal_pow, ofReal_one,
    mul_div_assoc, ← angular hr, ← integral_const_mul]
  congr 1
  funext u
  rw [plusDensity, ofReal_div, ofReal_pow, div_mul_eq_mul_div, mul_div_assoc]

lemma integral_plusDensity {x : ℝ} (hx : x ≠ 0) :
    ∫ u, plusDensity x u ∂σ = Real.exp (-|x| / 2) / (1 - Real.exp (-|x|)) := by
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simpa using moment hx 0

end OAI.ArithmeticGeometry.Langlands.ArchKernel
