module

public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

-- Match the complex normed-field instance used in the solution.
attribute [-instance] instCommCStarAlgebraComplex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Rationally independent complex logarithms of algebraic numbers are algebraically independent. -/
theorem algebraicIndependent_logarithms.{u} :
    ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ := by
  sorry

/-- Joint algebraic independence of π and the real logarithms of all primes. -/
theorem algebraicIndependent_pi_primeLogs :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate
