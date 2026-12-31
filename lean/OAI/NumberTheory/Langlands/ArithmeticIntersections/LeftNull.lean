module

public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LeftTransform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
import OAI.Analysis.Langlands.LaplaceConvolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth left null pulse

Convolve the left signal with a smooth bump (equivalently convolving the left
profile by a bump then tilting).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands
open MeasureTheory Real Filter
open scoped ContDiff SchwartzMap Convolution

local notation "mℝ" => ContinuousLinearMap.mul ℝ ℝ

private lemma decay {b : ℝ → ℝ} (hd : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |iteratedDeriv n (leftSignal ⋆[mℝ] b) x| ≤ C * exp (-(3/2*|x|)) := by
  induction n generalizing b with
  | succ n ih =>
    have e : deriv (leftSignal ⋆[mℝ] b) = leftSignal ⋆[mℝ] deriv b :=
      funext fun x => (hc.hasDerivAt_convolution_right mℝ
        continuous_leftSignal.locallyIntegrable (hd.of_le (by simp)) x).deriv
    rw [iteratedDeriv_succ', e]
    exact ih hd.deriv' hc.deriv
  | zero =>
    have hi : Integrable (fun t => exp (3/2*|t|) * |b t|) :=
      Continuous.integrable_of_hasCompactSupport
        (by have := hd.continuous; fun_prop)
        ((hc.comp_left (g := fun t => |t|) abs_zero).mul_left
          (f := fun t => exp (3/2*|t|)))
    refine ⟨∫ t, exp (3/2*|t|) * |b t|, integral_nonneg (fun _ => by positivity), fun x => ?_⟩
    rw [iteratedDeriv_zero, ← convolution_flip, convolution_def, ← Real.norm_eq_abs,
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun t => ?_)
    change ‖leftSignal (x-t) * b t‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (leftSignal_nonneg _),
      mul_right_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases le_total 0 (x-t) with h|h
    · rw [leftSignal_zero h]
      exact (exp_pos _).le
    · refine (leftSignal_le _).trans (exp_le_exp.mpr ?_)
      have a := abs_add_le (x-t) t
      rw [sub_add_cancel, abs_of_nonpos h] at a
      linarith

private lemma schwartz_decay {b : ℝ → ℝ} (hd : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (leftSignal ⋆[mℝ] b) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := decay hd hc n
  refine ⟨k.factorial * C, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans ?_
  rw [mul_comm C, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hC
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm,
    ← div_le_iff₀ (by positivity)]
  exact (pow_div_factorial_le_exp _ (abs_nonneg x) _).trans (exp_le_exp.mpr
    (by linarith [abs_nonneg x]))

private lemma smooth_zero {b : ℝ → ℝ} (hd : Continuous b) (hc : HasCompactSupport b)
    {t : ℝ} (ht : riemannZeta (1/2 + Complex.I*t) = 0) :
    angFT (fun x => ((leftSignal ⋆[mℝ] b) x : ℂ)) t = 0 := by
  have hi : Integrable (fun x => (leftSignal x : ℂ)) := by
    simpa using (leftSignal_integrable (by norm_num : -(3/2) < (0:ℂ).re))
  have eq : (fun x => ((leftSignal ⋆[mℝ] b) x : ℂ)) =
      (fun x => (leftSignal x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x => (b x : ℂ)) := by
    ext x
    rw [convolution_def, convolution_def, ← integral_complex_ofReal]
    simp only [ContinuousLinearMap.mul_apply', Complex.ofReal_mul]
  rw [eq]
  exact (angFT_mul_convolution hi (hd.integrable_of_hasCompactSupport hc).ofReal t).trans
    (by rw [angFT_leftSignal ht, zero_mul])

/-- P1 wave:left. Any right endpoint, strictly positive everywhere to the left.
The signal is tilted already (the profile would be `exp(-x/2)*F x`).
The transform vanishes at all critical zeta zeros regardless of spectral system. -/
theorem exists_left_null (δ : ℝ) :
    ∃ F : 𝓢(ℝ, ℝ), (∀ x < δ, 0 < F x) ∧ (∀ x, δ ≤ x → F x = 0) ∧
      Integrable (fun x => exp (|x|/2) * F x) ∧
      (∀ n, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv n F x| ≤ C * exp (-(3/2*|x|))) ∧
      ∀ t : ℝ, riemannZeta (1/2 + Complex.I*t) = 0 → angFT (fun x => (F x : ℂ)) t = 0 := by
  let b : ContDiffBump (δ-1) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let F : 𝓢(ℝ, ℝ) := {
    toFun := leftSignal ⋆[mℝ] (⇑b)
    smooth' := b.hasCompactSupport.contDiff_convolution_right mℝ
      continuous_leftSignal.locallyIntegrable b.contDiff
    decay' := schwartz_decay b.contDiff b.hasCompactSupport }
  refine ⟨F, ?_, ?_, ?_, fun n => ?_, fun t => smooth_zero b.continuous b.hasCompactSupport⟩
  · intro x hx
    change 0 < ∫ y, leftSignal y * b (x-y)
    have hi : Integrable (fun y => leftSignal y * b (x-y)) :=
      (continuous_leftSignal.mul (b.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((b.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)).mul_left
          (f := leftSignal))
    refine (integral_pos_iff_support_of_nonneg
      (fun y => mul_nonneg (leftSignal_nonneg y) b.nonneg) hi).mpr ?_
    refine lt_of_lt_of_le (b := volume (Set.Ioo (x-δ) (min 0 (x-δ+1)))) ?_ ?_
    · exact isOpen_Ioo.measure_pos _
        (Set.nonempty_Ioo.mpr (lt_min (by linarith) (by linarith)))
    refine measure_mono_ae (ae_leftProfile_pos.mono fun y hy ym => ?_)
    obtain ⟨yl,yh⟩ := (ym : y ∈ Set.Ioo _ _)
    obtain ⟨y0,yh⟩ := lt_min_iff.mp yh
    have bp : 0 < b (x-y) := by
      apply b.pos_of_mem_ball
      rw [Metric.mem_ball, Real.dist_eq]
      exact (show _ < (1:ℝ) from abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact (mul_pos (show 0 < leftSignal y from mul_pos (exp_pos _) (hy y0)) bp).ne'
  · intro x hx
    have e (y : ℝ) : leftSignal y * b (x-y) = 0 := by
      by_cases h : x-y ∈ Function.support b
      · rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at h
        have := (abs_lt.mp (show _ < (1:ℝ) from h)).2
        rw [leftSignal_zero (by linarith), zero_mul]
      · rw [Function.notMem_support.mp h, mul_zero]
    change (∫ y, leftSignal y * b (x-y)) = 0
    simp_rw [e, integral_zero]
  · obtain ⟨C,_,h⟩ := decay b.contDiff b.hasCompactSupport 0
    rw [iteratedDeriv_zero] at h
    refine (ThetaAux.integrable_exp_neg_abs.const_mul C).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have e : |F x| ≤ C * exp (-(3/2*|x|)) := h x
    refine (mul_le_mul_of_nonneg_left e (exp_pos (|x|/2)).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add, show |x| / 2 + -(3/2*|x|) = -|x| by ring]
  · obtain ⟨C,_,h⟩ := decay b.contDiff b.hasCompactSupport n
    exact ⟨C,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
