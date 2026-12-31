module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LeftBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.Analysis.Langlands.LaplaceSeries

/-!
# Transform of the left pulse

Sum translates to identify the Mellin transform on a right half-plane, then
continue analytically after clearing poles (P1 wave:left).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands
open MeasureTheory Complex Set Filter
open scoped Topology

variable {z : ℂ}

lemma laplace_leftSeed (hz : -1 < z.re) :
    laplace (fun x => (leftSeed x : ℂ)) z = 1 / ((z+1)*(z+2)) := by
  have h1 : 0 < (z+1).re := by simp; linarith
  have h2 : 0 < (z+2).re := by simp; linarith
  rw [laplace_eq_integral]
  calc
    _ = ∫ x in Iic (0:ℝ), exp ((z+1)*x) - exp ((z+2)*x) := by
      rw [← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases h : x ∈ Iic 0
      · rw [indicator_of_mem h]
        dsimp only
        rw [leftSeed, max_eq_left (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr h)), smul_eq_mul]
        push_cast
        rw [add_mul, add_mul, exp_add, exp_add, one_mul, two_mul, exp_add]
        ring
      · simp [h, leftSeed_zero (le_of_not_ge h)]
    _ = _ := by
      rw [integral_sub (integrableOn_exp_mul_complex_Iic h1 _)
          (integrableOn_exp_mul_complex_Iic h2 _),
        integral_exp_mul_complex_Iic h1, integral_exp_mul_complex_Iic h2]
      have n1 := ne_zero_of_re_pos h1
      have n2 := ne_zero_of_re_pos h2
      simp only [ofReal_zero, mul_zero, exp_zero]
      field_simp
      ring

private lemma scale_factor (z : ℂ) {c : ℝ} (hc : 0 < c) :
    exp (z * (-Real.log c : ℝ)) = 1 / (c : ℂ)^z := by
  rw [ofReal_neg, ofReal_log hc.le, mul_neg, exp_neg, cpow_def_of_ne_zero
    (by exact_mod_cast hc.ne'), mul_comm z, one_div]

lemma laplace_leftSum (hz : 1 < z.re) :
    LaplaceIntegrable (fun x => (leftSum x : ℂ)) z ∧
      laplace (fun x => (leftSum x : ℂ)) z = riemannZeta z / ((z+1)*(z+2)) := by
  let a (n : ℕ) := -Real.log (n+1)
  have e n : 1 * exp (z * a n) = 1 / (n+1:ℂ)^z := by
    rw [one_mul, show a n = _ from rfl, scale_factor z (by positivity), ofReal_add,
      ofReal_natCast, ofReal_one]
  obtain ⟨hi,h⟩ := laplace_series_shift (a := a) (c := fun _ => 1)
    (leftSeed_integrable (by linarith : -1 < z.re)) (by
      simp_rw [e]
      exact ((by simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hz) :
        Summable (fun n : ℕ => 1 / (n+1:ℂ)^z))).norm)
  simp_rw [e] at h
  simp only [one_mul, a, sub_neg_eq_add] at h hi
  simp only [leftSum, ofReal_tsum]
  exact ⟨hi, h.trans (by rw [laplace_leftSeed (by linarith),
    zeta_eq_tsum_one_div_nat_add_one_cpow hz]; ring)⟩

lemma laplace_leftProfile_right (hz : 1 < z.re) :
    laplace (fun x => (leftProfile x : ℂ)) z =
      (1 - 2 * exp (z * (-Real.log 2 : ℝ))) * (riemannZeta z / ((z+1)*(z+2))) := by
  obtain ⟨hi,h⟩ := laplace_leftSum hz
  rw [show (fun x => (leftProfile x : ℂ)) = fun x =>
      (leftSum x : ℂ) - (2 : ℂ) * leftSum (x - -Real.log 2) by ext; simp [leftProfile]]
  rw [laplace_sub hi (show LaplaceIntegrable
      (fun x => (2:ℂ) * leftSum (x - -Real.log 2)) z from
    (hi.comp_sub_right (-Real.log 2)).const_smul 2),
    laplace_const_mul, laplace_comp_sub_right (fun x => (leftSum x : ℂ)),
    smul_eq_mul, h]
  ring

private lemma completed_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    z * (z-1) * riemannZeta z = 2 * xi z * (Gammaℝ z)⁻¹ := by
  let := thetaTheory
  rw [riemannZeta_def_of_ne_zero h0, ThetaTheory.xi_eq z h0 h1]
  ring

lemma laplace_leftProfile_xi (hz : -1 < z.re) :
    ((z+1)*(z+2)) * (z*(z-1)) * laplace (fun x => (leftProfile x : ℂ)) z =
      (1 - 2 * exp (z * (-Real.log 2 : ℝ))) * (2 * xi z * (Gammaℝ z)⁻¹) := by
  let := thetaTheory
  let U := {z : ℂ | -1 < z.re}
  have lhs : AnalyticOnNhd ℂ (fun z =>
      ((z+1)*(z+2)) * (z*(z-1)) * laplace (fun x => (leftProfile x : ℂ)) z) U := by
    intro w hw
    refine AnalyticAt.mul (by fun_prop) (analyticAt_laplace ?_)
    filter_upwards [continuous_re.continuousAt (lt_mem_nhds (show -1 < w.re from hw))]
      with s hs using leftProfile_integrable hs
  have rhs : AnalyticOnNhd ℂ (fun z =>
      (1 - 2 * exp (z * (-Real.log 2 : ℝ))) * (2 * xi z * (Gammaℝ z)⁻¹)) U := by
    intro w _
    exact AnalyticAt.mul (by fun_prop)
      ((analyticAt_const.mul (ThetaTheory.xi_entire.analyticAt w)).mul
        (differentiable_Gammaℝ_inv.analyticAt w))
  refine lhs.eqOn_of_preconnected_of_eventuallyEq rhs
    (convex_halfSpace_re_gt _).isPreconnected (show (2 : ℂ) ∈ U by norm_num [U]) ?_ hz
  filter_upwards [continuous_re.continuousAt (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))]
    with s (hs : 1 < s.re)
  have h0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have p : (s+1)*(s+2) ≠ 0 := mul_ne_zero
    (ne_zero_of_re_pos (by simp; linarith)) (ne_zero_of_re_pos (by simp; linarith))
  rw [laplace_leftProfile_right hs, ← completed_eq h0 h1]
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff p]
  ring

/-- Formula continued to the domain of convergence, away from removable factors. -/
lemma laplace_leftProfile (hz : -1 < z.re) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    laplace (fun x => (leftProfile x : ℂ)) z =
      (1 - 2 * exp (z * (-Real.log 2 : ℝ))) * riemannZeta z / ((z+1)*(z+2)) := by
  have p : (z+1)*(z+2) ≠ 0 := mul_ne_zero
    (ne_zero_of_re_pos (by simp; linarith)) (ne_zero_of_re_pos (by simp; linarith))
  rw [eq_div_iff p]
  apply mul_left_cancel₀ (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  linear_combination (laplace_leftProfile_xi hz) -
    (1 - 2 * exp (z * (-Real.log 2 : ℝ))) * (completed_eq h0 h1)

/-- Fourier vanishing at scalar critical zeros. -/
lemma angFT_leftSignal {t : ℝ} (ht : riemannZeta (1/2 + I*t) = 0) :
    angFT (fun x => (leftSignal x : ℂ)) t = 0 := by
  have e : (fun x => (leftSignal x : ℂ)) = fun x : ℝ =>
      exp (1/2 * x) • (leftProfile x : ℂ) := by
    ext
    simp [leftSignal, div_eq_mul_inv, mul_comm]
  have hz : (1/2 + I*t).re = 1/2 := by simp
  rw [e, ← laplace_I_mul, laplace_exp_smul (fun x => (leftProfile x : ℂ)), add_comm,
    laplace_leftProfile (by rw [hz]; norm_num)
      (ne_zero_of_re_pos (by rw [hz]; norm_num)) (by intro h; rw [h] at hz; norm_num at hz),
    ht]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections
