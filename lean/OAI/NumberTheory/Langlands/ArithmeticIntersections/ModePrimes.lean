module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePositive
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
import OAI.NumberTheory.Langlands.BetaTest

/-!
# Prime coefficients of a mode
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G}

/-- Prime coefficients, including omitted primes. -/
def fullCoeff (w : Kernel ℝ G) (ρ : UDual G) (m : Nat.Primes × ℕ+) : ℂ :=
  ρ.dim * charMoment (w (primeTime m)) ρ

lemma HasFullLaw.fullCoeff_of_notMem (hw : HasFullLaw S h w)
    (ρ : UDual G) {m : Nat.Primes × ℕ+} (hm : m.1 ∉ S) :
    fullCoeff w ρ m = ρ.dim * traceCoeff h ρ m := by
  rw [fullCoeff, hw.atPrime m hm, traceCoeff]

lemma norm_fullCoeff_le (w : Kernel ℝ G) [IsMarkovKernel w] (ρ : UDual G)
    (m : Nat.Primes × ℕ+) : ‖fullCoeff w ρ m‖ ≤ ρ.dim := by
  rw [fullCoeff, norm_mul, norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (norm_charMoment_le _ _)

variable [OpensMeasurableSpace G]


lemma IsSpectrum.modeWave_hasPrimeCoeffs (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (ρ : UDual G) :
    Explicit.HasPrimeCoeffs (modeWave S h ρ) (fullCoeff w ρ) := by
  have := hw.prob
  refine ⟨(ρ.dim : ENNReal) • archMeasure (1/2),
    fun x _ ↦ by simp, fun x hx ↦ ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (archMeasure_Ici_lt_top (by positivity) hx)
  intro f hf hc hpos
  have hneg {x} (hx : x ≤ 0) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hn ↦ hx.not_gt (hpos hn))
  have hi := integrable_betaMeasure_of_test univ hf hc (hneg le_rfl)
  rw [betaMeasure, integrable_add_measure] at hi
  have h1 := integrable_mul_charMoment hi.1 w ρ
  have h2 := integrable_mul_charMoment hi.2 w ρ
  rw [hs.modeWave_of_zero hw ρ hf hc (hneg le_rfl)]
  rw [integral_congr_ae (g := fun x ↦ f x * charMoment (w x) ρ) (by
    filter_upwards [betaMeasure_ae_pos univ] with x hx
    rw [hneg (neg_nonpos.mpr hx.le), zero_mul, add_zero])]
  have e : (ρ.dim : ℂ) * (∫ x, f x * charMoment (w x) ρ ∂primeMeasure univ) =
      ∑' m, primeWeight m * fullCoeff w ρ m * f (primeTime m) := by
    rw [integral_primeMeasure_indicator h2, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [indicator_of_mem (by simp), Complex.real_smul, fullCoeff]
    ring
  rw [betaMeasure, integral_add_measure h1 h2, mul_add, e, add_sub_cancel_right,
    norm_mul, norm_natCast, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi.1.norm
    (Eventually.of_forall fun x ↦ ?_)) (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_charMoment_le _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
