module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.NumberTheory.Langlands.PrimeMeasure
import OAI.NumberTheory.Langlands.ArchInversion

/-!
# Scalar residual and spectral pair

Applies the digamma difference formula; supplies the scalar case of P1 modes:variation,
modes:increment.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory
open Complex
open scoped ContDiff

variable {S : Set Nat.Primes}

lemma integrable_cis_prime (hS : IsSparse S) (t : ℝ) :
    Integrable (fun x : ℝ => exp (-I*t*x)) (primeMeasure S) := by
  have := hS.finite_primeMeasure
  exact Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (by simp [norm_exp]))

lemma scalarResidual_eq (hS : IsSparse S) (t : ℝ) :
    scalarResidual S t =
      2 * (digammaℝ (1/2 + I*t)).re -
      2 * (∫ x, exp (-I*t*x) ∂primeMeasure S).re := by
  classical
  have e : (∫ x, exp (-I*t*x) ∂primeMeasure S).re =
      ∫ x, RCLike.re (exp (-I*t*x)) ∂primeMeasure S :=
    (integral_re (integrable_cis_prime hS t)).symm
  rw [e, integral_primeMeasure (integrable_cis_prime hS t).re, scalarResidual]
  congr 2
  simpa [exp_re, Set.indicator] using!
    (tsum_subtype {m : Nat.Primes × ℕ+ | m.1 ∈ S}
      (fun m => primeWeight m * Real.cos (t * primeTime m))).symm

lemma scalarResidual_variation (hS : IsSparse S) :
    HasBetaVariation S 1 (scalarResidual S) := by
  refine ⟨hS, measurable_const, fun _ => by simp, fun t => ?_⟩
  have := hS.finite_primeMeasure
  have hi := integrable_betaOsc hS (b := 1) measurable_const (fun _ => by simp) t
  simp only [Pi.one_apply, mul_one, betaMeasure, integrable_add_measure] at hi
  have dg : digammaℝ (1/2) - digammaℝ (1/2 + I*t) =
      ∫ x, (exp (-I*t*x) - 1) ∂archMeasure (1/2) := by
    simpa using digammaℝ_vertical (a := 1/2) (by norm_num) t
  rw [scalarResidual_eq hS, scalarResidual_eq hS]
  simp only [betaOsc, Pi.one_apply, mul_one, ofReal_zero, mul_zero, zero_mul, add_zero, exp_zero]
  rw [betaMeasure, integral_add_measure hi.1 hi.2, ← dg,
    integral_sub (integrable_cis_prime hS t) (integrable_const 1), add_re, sub_re, sub_re]
  ring

lemma scalarResidual_smooth (hS : IsSparse S) : ContDiff ℝ ∞ (scalarResidual S) :=
  (scalarResidual_variation hS).smooth

lemma scalarResidual_log_bound (hS : IsSparse S) :
    ∃ C : ℝ, ∀ t, |scalarResidual S t| ≤ C * Real.log (2 + |t|) :=
  (scalarResidual_variation hS).log_bound

lemma scalarResidual_poly (hS : IsSparse S) : IsPolyDensity (scalarResidual S) :=
  .of_log (scalarResidual_smooth hS).continuous.measurable (scalarResidual_log_bound hS)

open scoped ComplexConjugate in
lemma scalarResidual_neg (hS : IsSparse S) (t : ℝ) :
    scalarResidual S (-t) = scalarResidual S t := by
  have e : betaOsc S 1 (-t) = conj (betaOsc S 1 t) := by
    simp [betaOsc, ← integral_conj, ← exp_conj]
  rw [(scalarResidual_variation hS).eq (-t), (scalarResidual_variation hS).eq t, e, conj_re]

namespace ScalarSpectrum

variable {μ ν : Measure ℝ}

lemma to_pair (h : ScalarSpectrum S μ) (hS : IsSparse S) :
    IsSpectralPair S 1 1 μ (scalarResidual S) :=
  ⟨h.represents, h.growth, fun _ hK =>
    (hK.inter_right Measure.isClosed_support).finite
      (h.discrete.mono Set.inter_subset_right),
   scalarResidual_smooth hS, scalarResidual_log_bound hS⟩

lemma unique (h : ScalarSpectrum S μ) (h' : ScalarSpectrum S ν) (hS : IsSparse S) :
    μ = ν :=
  ((h.to_pair hS).unique (h'.to_pair hS)).1

lemma eq_spectralMeasure (h : ScalarSpectrum S μ) (hS : IsSparse S) :
    μ = spectralMeasure S 1 1 :=
  (h.to_pair hS).eq_spectralMeasure

lemma eq_spectralResidual (h : ScalarSpectrum S μ) (hS : IsSparse S) :
    scalarResidual S = spectralResidual S 1 1 :=
  (h.to_pair hS).eq_spectralResidual

lemma canonical (h : ScalarSpectrum S μ) (hS : IsSparse S) :
    ScalarSpectrum S (spectralMeasure S 1 1) :=
  (h.eq_spectralMeasure hS) ▸ h

end ScalarSpectrum

end OAI.NumberTheory.Langlands.ArithmeticIntersections
