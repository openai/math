module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala

/-!
# Inputs for the arithmetic-realization core
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel

/-- The price inequality, in metric score form. -/
class Funded [VerticalSystem] : Prop where
  funded [HaveSun] :
    ∃ S : Story.Schedule,
      ∀ (B : Base) [B.Regular] [Full B.R] [SlopeTensor B.R]
        [∀ v : B.ground, v.val.Central],
      ∀ (f : UFrame ℕ) [RawFree f], ∀ (d : Press B), d.Ready →
        ∀ E : Finset Nat.Primes, (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ E →
          (d.menu S E).Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
