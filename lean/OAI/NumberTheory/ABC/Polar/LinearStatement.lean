module
public import OAI.NumberTheory.ABC.Polar.Moments
public import OAI.NumberTheory.ABC.Polar.Retraction
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Polarization: linear retraction interface (§5)

Replacement for `polar:linear`. See also the triangular retraction
interface for mathematical background.
-/

@[expose] public section
namespace OAI.NumberTheory.ABC.Polar

open Fintype Filter

/-- Basic simultaneous retraction for linear forms modulo all large
primes. Also records that the columns of `A` are independent mod `p`. -/
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)

end OAI.NumberTheory.ABC.Polar
