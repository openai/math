module

public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs
public import OAI.NumberTheory.Langlands.UnitDefs

/-!
# The atomic and residual parts of a spectrum

Generic definitions in terms of the prime coefficients. See P1, formulas
`modes:primeformula`, `modes:explicit`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Characterizing properties of a pair `(M,r)` of atomic measure and residual density,
in terms of the omission set `S`, pole coefficient `a` and prime coefficients `b`. -/
structure IsSpectralPair (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (M : Measure ℝ) (r : ℝ → ℝ) : Prop where
  /-- Prime formula: the kernel represents `M - r dt`. -/
  represents : RepresentsKernel S a b M r
  /-- Unit-interval mass bound. -/
  growth : HasUnitBound M (fun t => Real.log (2 + |t|))
  /-- Locally finite spectral support. -/
  discrete (K : Set ℝ) (hK : IsCompact K) : (K ∩ M.support).Finite
  /-- Smoothness of the density. -/
  smooth : ContDiff ℝ ∞ r
  /-- Logarithmic bound for the density. -/
  log_bound : ∃ C : ℝ, ∀ t, |r t| ≤ C * Real.log (2 + |t|)

section
variable (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)

/-- Choose an atomic-residual pair if there is one. -/
def spectralPair : Measure ℝ × (ℝ → ℝ) :=
  Classical.epsilon fun p => IsSpectralPair S a b p.1 p.2

/-- Spectral measure (atomic part). -/
def spectralMeasure : Measure ℝ := (spectralPair S a b).1

/-- Spectral residual (density). -/
def spectralResidual : ℝ → ℝ := (spectralPair S a b).2

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections
