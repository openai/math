module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import Mathlib.Probability.Kernel.Defs
public import OAI.NumberTheory.Langlands.BetaDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs

/-!
# Properties of the spectrum

Outputs used in wave construction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Real type: an equivariant antiunitary involution. -/
def HasRealType (ρ : UDual G) : Prop :=
  ∃ J : ρ.Space → ρ.Space, Function.Involutive J ∧
    (∀ x y, J (x+y) = J x + J y) ∧
    (∀ (c : ℂ) x, J (c • x) = conj c • J x) ∧ (∀ x, ‖J x‖ = ‖x‖) ∧
    ∀ (g : G) x, J (ρ.act g x) = ρ.act g (J x)

variable [MeasurableSpace G]

/-- Conjugation invariance, including for non-Borel σ-algebras. -/
def IsCentralMeasure (μ : Measure G) : Prop :=
  ∀ k : G, mapOrZero (fun g ↦ k * g * k⁻¹) μ = μ

omit [TopologicalSpace G] in
theorem IsCentralMeasure.map_eq {μ : Measure G} (h : IsCentralMeasure μ) (k : G) :
    μ.map (fun g ↦ k * g * k⁻¹) = μ :=
  (mapOrZero_eq_self_iff.mp (h k)).2

omit [TopologicalSpace G] in
theorem isCentralMeasure_iff [MeasurableMul G] (μ : Measure G) :
    IsCentralMeasure μ ↔ ∀ k : G, μ.map (fun g ↦ k * g * k⁻¹) = μ := by
  constructor
  · exact fun h ↦ h.map_eq
  · intro h k
    rw [mapOrZero_eq_map (by fun_prop)]
    exact h k

/-- The coefficients `D_ρ` in `modes:resolvent`, with `a` the pole coefficient. -/
def shortCoeff (M : Measure ℝ) (a : ℝ) (B : ℝ → ℝ) : ℝ :=
  (∫ t, ‖angFT (fun x => (B x : ℂ)) t‖ ^ 2 ∂M) / (2 * π) -
    2 * a * (∫ x, Real.exp (x / 2) * B x) * ∫ x, Real.exp (-x / 2) * B x

/-- A test on a short interval. -/
structure ShortTest (B : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ B
  measurable : Measurable B
  compact : HasCompactSupport B
  short : Metric.diam (tsupport B) < Real.log 2
  bdd : ∃ C : ℝ, ∀ x, B x ≤ C
  decay : ∃ C : ℝ, ∀ t, ‖angFT (fun x => (B x : ℂ)) t‖ ≤ C / (1 + |t|)

/-- Resolvent probabilities (`modes:resolvent`) given weights `D` and scalar baseline `d`. -/
structure HasResolvent (D : UDual G → ℝ) (d : ℝ) : Prop where
  le (ρ) : d ≤ D ρ
  exists_measure (a : ℝ) (ha : |d| < a) :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ IsCentralMeasure μ ∧
      mapOrZero (·⁻¹) μ = μ ∧ ∀ ρ, charMoment μ ρ = ↑((a + d) / (a + D ρ))

/-- Residual law. In the notation of `modes:residual`, `η_ρ` has density minus the
normalized character moment under `ω`, against β. -/
structure HasResidualLaw (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ω : Kernel ℝ G) : Prop where
  prob : IsMarkovKernel ω
  central (x) : IsCentralMeasure (ω x)
  variation (ρ) (t : ℝ) :
    modeResidual S h ρ t = modeResidual S h ρ 0 -
      2 * (∫ x, (Complex.exp (-Complex.I * t * x) - 1) * charMoment (ω x) ρ
        ∂betaMeasure S).re


/-- Spectrum properties, including coefficient and probability bounds. -/
structure IsSpectrum (S : Set Nat.Primes) (h : Nat.Primes → Measure G) : Prop where
  sparse : IsSparse S
  scalar : ScalarSpectrum S (spectralMeasure S 1 1)
  prob (p) : IsProbabilityMeasure (h p)
  central (p) : p ∉ S → IsCentralMeasure (h p)
  pair (ρ) : IsSpectralPair S (poleCoeff ρ) (traceCoeff h ρ)
    (modeMeasure S h ρ) (modeResidual S h ρ)
  ne_zero (ρ) : modeMeasure S h ρ ≠ 0
  mass (ρ t) : t ∈ (modeMeasure S h ρ).support →
    2 * π ≤ ρ.dim * (modeMeasure S h ρ).real {t}
  mass_zero (ρ) : HasRealType ρ → 0 ∈ (modeMeasure S h ρ).support →
    4 * π ≤ ρ.dim * (modeMeasure S h ρ).real {0}
  reflection (ρ σ : UDual G) (hc : ∀ g, conj (ρ.char g) = σ.char g) :
    (modeMeasure S h ρ).map (fun x => -x) = modeMeasure S h σ
  residual : ∃ ω, HasResidualLaw S h ω
  resolvent (B) : ShortTest B →
    HasResolvent (fun ρ => shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B)
      (shortCoeff (spectralMeasure S 1 1) 1 B)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
