module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.ConjugacyImpl

/-!
# Conjugacy from the modular symbol
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open BSD BSD.Common Polynomial

variable {q : Nat.Primes} {n : ℕ} (χ : Character q n) (A : AV ℚ)

/-- Theta values away from z=1 are obtained by evaluating one polynomial. -/
theorem rational_theta (hA : A.dim = 1) (hg : A.GoodAt (ratPlace q)) :
    ∃ f : Polynomial ℚ, ∀ z : ℂ, z^n = 1 → z ≠ 1 → aeval z f = χ.theta A.spec z := by
  exact rational_theta_aux χ ⟨A,hA⟩ hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
