module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.NumberTheory.Langlands.Inverts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelResponse
import OAI.Analysis.Langlands.CorrConv
import OAI.NumberTheory.Langlands.TimeCorrBasic
import OAI.Analysis.Langlands.TimeCorrLaplace
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.PolyDensity

/-!
# Short tests and their spectral costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands
open _root_.MeasureTheory Filter Set
open Complex
open scoped Real ComplexConjugate

/-- Spectral power. -/
def shortPower (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖angFT (fun x => (B x : ℂ)) t‖ ^ 2

/-- Time autocorrelation. -/
def shortCorr (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, B y * B (y + x)

/-- Pole contribution. -/
def shortPole (B : ℝ → ℝ) : ℝ :=
  2 * (∫ x, Real.exp (x / 2) * B x) * ∫ x, Real.exp (-x / 2) * B x

/-- Positive cost before correcting for poles. -/
def shortCost (B : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  (∫ t, shortPower B t ∂μ) / (2*π)

lemma shortCoeff_eq (μ : Measure ℝ) (a : ℝ) (B : ℝ → ℝ) :
    shortCoeff μ a B = shortCost B μ - a * shortPole B := by
  unfold shortCoeff shortCost shortPole shortPower
  ring

lemma shortPower_nonneg (B : ℝ → ℝ) (t) : 0 ≤ shortPower B t := sq_nonneg _

lemma shortCost_nonneg (B : ℝ → ℝ) (μ) : 0 ≤ shortCost B μ :=
  div_nonneg (integral_nonneg (shortPower_nonneg _)) (by positivity)

lemma shortPower_continuous (B : ℝ → ℝ) : Continuous (shortPower B) :=
  (continuous_angFT _).norm.pow _

lemma shortPower_neg (B : ℝ → ℝ) (t) : shortPower B (-t) = shortPower B t := by
  unfold shortPower
  have h := angFT_conj (fun x => (B x : ℂ)) t
  simp only [conj_ofReal] at h
  rw [h, norm_conj]

private lemma corr_time (B : ℝ → ℝ) :
    (fun t => (shortCorr B t : ℂ)) = timeCorr (fun x => (B x : ℂ)) (fun x => (B x : ℂ)) := by
  ext x : 1
  simp [shortCorr,timeCorr,← integral_complex_ofReal]

lemma shortCorr_neg (B : ℝ → ℝ) (x) : shortCorr B (-x) = shortCorr B x := by
  have h := timeCorr_neg (fun x => (B x : ℂ)) (fun x => (B x : ℂ)) x
  simpa [← corr_time] using h

namespace ShortTest

variable {B : ℝ → ℝ} (h : ShortTest B)
include h

lemma signal : IsSignal B := by
  obtain ⟨C,hC⟩ := h.bdd
  exact ⟨h.measurable, h.compact, C, fun x => (Real.norm_of_nonneg (h.nonneg x)).trans_le (hC x)⟩

lemma intC : Integrable (fun x => (B x : ℂ)) := h.signal.integrable.ofReal

lemma pole_nonneg : 0 ≤ shortPole B :=
  mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (by positivity) (h.nonneg x)))
    (integral_nonneg fun x => mul_nonneg (by positivity) (h.nonneg x))

lemma corr_nonneg (x) : 0 ≤ shortCorr B x :=
  integral_nonneg fun _ => mul_nonneg (h.nonneg _) (h.nonneg _)

lemma corr_le (x) : shortCorr B x ≤ shortCorr B 0 := by
  have hi : Integrable (fun x => ‖(B x : ℂ)‖ ^ 2) := by
    simpa [pow_two] using! (h.signal.mul h.signal).integrable (μ := volume)
  simpa [← corr_time, abs_of_nonneg (h.corr_nonneg _)]
    using norm_timeCorr_self_le (f := fun x => (B x : ℂ)) hi x

set_option backward.isDefEq.respectTransparency.types false in
lemma corr_continuous : Continuous (shortCorr B) := by
  have hb : IsSignal (B : Multiplicative ℝ → ℝ) := h.signal
  exact hb.continuous_mulCorr (G := Multiplicative ℝ) (μ := volume) hb

lemma corr_continuousC : Continuous (fun x => (shortCorr B x : ℂ)) :=
  continuous_ofReal.comp h.corr_continuous

lemma span {x y} (hx : B x ≠ 0) (hy : B y ≠ 0) : y-x ≤ Metric.diam (tsupport B) :=
  (le_abs_self _).trans (Metric.dist_le_diam_of_mem h.compact.isBounded
    (subset_tsupport B hy) (subset_tsupport B hx))

lemma corr_span {x} (hx : shortCorr B x ≠ 0) : |x| ≤ Metric.diam (tsupport B) := by
  have hx' : (shortCorr B x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [congrFun (corr_time B) x] at hx'
  obtain ⟨y,hy,hx⟩ := timeCorr_support hx'
  rw [ofReal_ne_zero] at hy hx
  exact abs_le.mpr ⟨by linarith [h.span hx hy], by simpa using h.span hy hx⟩

lemma corr_support :
    Function.support (fun x => (shortCorr B x : ℂ)) ⊆ Ioo (-Real.log 2) (Real.log 2) :=
  fun _ hx => abs_lt.mp ((h.corr_span (ofReal_ne_zero.mp hx)).trans_lt h.short)

lemma corr_compactC : HasCompactSupport (fun x => (shortCorr B x : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h.corr_support.trans Ioo_subset_Icc_self)

lemma angFT_corr : angFT (fun x => (shortCorr B x : ℂ)) =
    fun t => (shortPower B t : ℂ) := by
  ext t : 1
  rw [corr_time, angFT_timeCorr h.intC h.intC, conj_mul', shortPower, ofReal_pow]

lemma pole_corr :
    pole (fun x => (shortCorr B x : ℂ)) = shortPole B := by
  have hi (z) : LaplaceIntegrable (fun x => (B x : ℂ)) z :=
    ((h.signal.map continuous_ofReal ofReal_zero).continuous_mul
      (g := fun x : ℝ => exp (z*x)) (by fun_prop)).integrable
  rw [pole_laplace h.corr_continuousC h.corr_compactC, corr_time,
    laplace_timeCorr (hi _) (hi _), laplace_timeCorr (hi _) (hi _)]
  simp only [map_neg, map_div₀, map_one, map_ofNat, neg_neg]
  have p : laplace (fun x => (B x : ℂ)) (1/2) = (∫ x, Real.exp (x / 2)*B x : ℝ) := by
    simp [laplace, ← integral_complex_ofReal, div_eq_mul_inv, mul_comm]
  have m : laplace (fun x => (B x : ℂ)) (-(1/2)) = (∫ x, Real.exp (-x / 2)*B x : ℝ) := by
    simp [laplace, ← integral_complex_ofReal, div_eq_mul_inv, mul_comm]
  rw [p,m,conj_ofReal,conj_ofReal,shortPole,ofReal_mul,ofReal_mul,ofReal_ofNat]
  ring

lemma power_decay :
    ∃ C, ∀ t, (1 + |t|)^2 * ‖shortPower B t‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.decay
  refine ⟨C^2, fun t => ?_⟩
  rw [Real.norm_of_nonneg (shortPower_nonneg ..), shortPower, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀' (by positivity)).mp (hC t)) _

lemma power_decay' :
    ∃ C, ∀ t, (1+t^2)*‖(shortPower B t : ℂ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.power_decay
  refine ⟨C, fun t => ?_⟩
  rw [norm_real]
  exact (mul_le_mul_of_nonneg_right
    (by linarith [sq_abs t,abs_nonneg t]) (norm_nonneg _)).trans (hC t)

lemma power_integrable {μ : Measure ℝ} (hu : HasUnitBound μ (fun t => Real.log (2 + |t|))) :
    Integrable (shortPower B) μ := by
  obtain ⟨C,hC⟩ := h.power_decay
  exact integrable_of_power_decay (shortPower_continuous B).aestronglyMeasurable
    (hu.integrable_neg_rpow_log (by norm_num)) hC

lemma power_log : Integrable (fun t => shortPower B t * Real.log (2 + |t|)) := by
  have hm : Measurable fun t : ℝ => Real.log (2 + |t|) := by fun_prop
  simpa only [smul_eq_mul,mul_comm] using
    (integrable_weightMeasure hm (fun t => Real.log_nonneg (by linarith [abs_nonneg t]))).mp
      (h.power_integrable (hasUnitBound_weight_log 1 (by simp)))

lemma inverts : Inverts (fun x => (shortCorr B x : ℂ)) (fun t => (shortPower B t : ℂ)) := by
  rw [← h.angFT_corr]
  refine inverts_angFT (h.corr_continuousC.integrable_of_hasCompactSupport h.corr_compactC)
    h.corr_continuousC ?_
  simpa [h.angFT_corr,abs_of_nonneg (shortPower_nonneg ..)] using h.power_log

lemma int_power : Integrable (shortPower B) :=
  h.inverts.zero.1.re

lemma integral_power : (∫ t, shortPower B t) = 2*π*shortCorr B 0 := by
  have e := h.inverts.zero.2
  rw [integral_complex_ofReal] at e
  exact_mod_cast e

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
  {μ : Measure ℝ} {r : ℝ → ℝ}

lemma int_residual (hp : IsSpectralPair S a b μ r) :
    Integrable (fun t => shortPower B t * r t) := by
  have e := (hp.decay_integrable
    (continuous_ofReal.comp (shortPower_continuous B)).measurable h.power_decay').2
  simp only [Function.comp_apply,← ofReal_mul] at e
  exact e.re

lemma formula (hp : IsSpectralPair S a b μ r) :
    shortCoeff μ a B = (∫ t, shortPower B t * r t) / (2*π) := by
  have e := hp.extended h.corr_continuousC h.corr_compactC (by
    rw [h.angFT_corr]; exact h.power_decay')
  rw [h.angFT_corr, timeKernel_short _ _ _ h.corr_support, h.pole_corr] at e
  have e' : (∫ t, shortPower B t ∂μ) - (∫ t, shortPower B t * r t) = 2*π*(a * shortPole B) := by
    rw [← ofReal_inj]
    simpa only [ofReal_sub,← integral_complex_ofReal,ofReal_mul,ofReal_ofNat] using e
  rw [shortCoeff_eq, shortCost, sub_eq_iff_eq_add.mp e', add_div,
    mul_div_cancel_left₀ _ (by positivity)]
  abel

end ShortTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections
