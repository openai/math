module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Moment conditions for equivariant polarization

See `polar:moments` and `polar:signs` in §5.
-/

@[expose] public section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

/-- Second and fourth moment conditions on the rows of an integral matrix. -/
structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2

/-- Existence of sign matrices satisfying the moment conditions. -/
def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A

end OAI.NumberTheory.ABC.Polar
