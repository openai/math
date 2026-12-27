module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.TwImpl

/-! Twisted S-depleted nonvanishing.
The nonvanishing at s = 1 persists after removing the Euler factors
at any finite set S (`rohrlich_twS`). -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Filter
open Nat (Primes)

theorem rohrlich_twS (E : EC ℚ) (p : ℕ) [Fact p.Prime] (d : ℕ) [NeZero d] :
    ∀ᶠ k : ℕ in atTop, ∀ (ψ : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ (p^k)),
      χ.IsPrimitive → ∀ (S : Finset Primes) (u : Primes → ℂ),
        (∀ q : Primes, q ∉ S → u q = ψ q.val * χ q.val) → E.twS S u ≠ 0 := by
  exact BSD.P6.Rohrlich.rohrTw E p d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
