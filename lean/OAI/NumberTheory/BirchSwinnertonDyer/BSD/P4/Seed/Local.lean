module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.OnePrime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Enhance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Morning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Trimmers

/-!
# Local interpolation at one prime
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open P2

theorem exact_patch (R : Realization) [R.World] (P : Primary) (lo : P.Low)
    (p : Nat.Primes) {β : ℝ}
    (h : (p : ℝ)^2 * Real.log p / (p - 1 : ℝ) ≤ β) (B : ℝ) :
    Nonempty (Patch R P p β B) :=
  (⟨P,lo,h⟩ : Show R p β B).patch (enhance (trims R p))

theorem interpolates (R : Realization) [R.World] (P : Primary) (lo : P.Low) :
    Interpolates R P :=
  fun p => ⟨_,fun _ h => exact_patch R P lo p h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
