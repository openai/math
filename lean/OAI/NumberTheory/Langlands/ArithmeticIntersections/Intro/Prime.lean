module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.UnitaryDualUnit

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Prime theorem: conclusions given the spectrum

Intro to Paper 1, headlines on the interpolation kernel. Final assembly in `EnergyAndPrimeLaw` module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro

open _root_.MeasureTheory
open scoped Real ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

structure Atomic (ρ : UDual G) : Prop where
  nonzero : modeMeasure S h ρ ≠ 0
  mass (x) : x ∈ (modeMeasure S h ρ).support → 2 * π / ρ.dim ≤ (modeMeasure S h ρ).real {x}
  discrete (K : Set ℝ) : IsCompact K → (K ∩ (modeMeasure S h ρ).support).Finite
  growth : HasUnitBound (modeMeasure S h ρ) (fun x => Real.log (2 + |x|))

/-- The prime prescription on real bandlimited Schwartz functions. -/
abbrev N (ρ : UDual G) :=
  prescription S (poleCoeff ρ) (traceCoeff h ρ)

open scoped Classical in
/-- Conclusions of `intro:prime`. Tempered signed measures presented as
differences of two temperate measures; `extension` presents the measure
as the atomic part M minus a smooth density (`weightMeasure` weights by
the positive part of the indicated function). `scalarResidual` is exactly
the formula in the theorem. -/
structure PrimeLaw : Prop where
  atomic (ρ) : Atomic S h ρ
  smooth (ρ) : ContDiff ℝ ∞ (modeResidual S h ρ)
  extension (ρ) :
    Extends (N S h ρ)
      (modeMeasure S h ρ + weightMeasure volume (fun t => -modeResidual S h ρ t))
      (weightMeasure volume (modeResidual S h ρ))
  unique (ρ μ ν μ' ν') :
    Extends (N S h ρ) μ ν → Extends (N S h ρ) μ' ν' → μ + ν' = μ' + ν
  trivial : modeResidual S h 1 = scalarResidual S
  summable (x : ℝ) : Summable (fun q : Nat.Primes × ℕ+ =>
    if q.1 ∈ S then primeWeight q * Real.cos (x * primeTime q) else 0)
  zeros (x) : x ∈ (modeMeasure S h 1).support → riemannZeta (1/2 + Complex.I*x) = 0

variable {S h}

theorem atomic_of_spectrum (s : IsSpectrum S h) (ρ) : Atomic S h ρ where
  nonzero := s.ne_zero ρ
  mass _ hx := by
    have hd : (0 : ℝ) < ρ.dim := by exact_mod_cast URep.Class.dim_pos_of_simple ρ.property
    exact (div_le_iff₀' hd).mpr (s.mass ρ _ hx)
  discrete := (s.pair ρ).discrete
  growth := (s.pair ρ).growth

theorem PrimeLaw.of_spectrum [IsTopologicalGroup G] [BorelSpace G]
    (s : IsSpectrum S h) : PrimeLaw S h where
  atomic := atomic_of_spectrum s
  smooth ρ := (s.pair ρ).smooth
  extension ρ := extends_of_signed (s.pair ρ).signed
  unique _ _ _ _ _ := Extends.unique
  trivial := (modeResidual_one _ s.prob).trans (s.scalar.eq_spectralResidual s.sparse).symm
  summable x := by
    have e := (summable_subtype_iff_indicator (f := primeWeight)
      (s := {q : Nat.Primes × ℕ+ | q.1 ∈ S})).mp s.sparse.summable_primeWeight
    apply e.of_norm_bounded
    intro q
    by_cases hq : q.1 ∈ S
    · simpa [Set.indicator, hq, Real.norm_eq_abs, abs_of_pos (primeWeight_pos q)]
        using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x * primeTime q)) (primeWeight_pos q).le
    simp [Set.indicator, hq]
  zeros := s.scalar_one.zeros

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro
