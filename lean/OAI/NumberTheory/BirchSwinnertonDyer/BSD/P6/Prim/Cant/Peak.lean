module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Pressure.PressureAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Refrain

/-!
# Gaussian ledger: primitivity
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant

open Nat (Primes)
open Brand

public theorem peak {p : Primes} (hp : p.val ≠ 2) (τ : Branch p) :
    ∃ y D b z h,
      (Star.E 1).Ledger {⟨2, Nat.prime_two⟩, p} τ y D b z h ∧ IsUnit b ∧ IsUnit h := by
  exact (Resonance.pressure hp).peak τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
