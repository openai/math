module

public import OAI.NumberTheory.Langlands.ExplicitData.AnalyticDefs
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs

/-!
# Comparing spectral expansions to local data

Interface for P1 §27 uniqueness decision via recurrence. This is the specific
form used across papers: prime-specific version with summable first discrepancy.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Explicit

open Complex MeasureTheory Set
open scoped ContDiff

/-- P1 §27 Corollary uni:primes as used in the manuscripts. -/
class Uniqueness : Prop where
  compare {E : (ℝ → ℂ) → ℂ} {b : Nat.Primes × ℕ+ → ℂ} {D : ExplicitData}
    (spectral : IsSpectral E)
    (primes : HasPrimeCoeffs E b)
    (bdd : BddCoeffs b)
    (analytic : D.IsAnalytic)
    (shifts : ∀ μ ∈ D.pos + D.neg, -(1/2) < μ.re)
    (bddD : BddCoeffs D.coeff)
    (first : Summable (fun p ↦
      primeWeight (p,1) * (b (p,1) - D.coeff (p,1)))) :
    (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → E h = D.trace h) ∧
    b = D.coeff

end OAI.NumberTheory.Langlands.Explicit
