module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Aria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Cadenza

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant

open Nat (Primes)
open Brand

public theorem Pressure.peak {p : Primes} {hp : p.val ≠ 2} (h : Pressure hp) (τ : Branch p) :
    ∃ y D b z h,
      (Star.E 1).Ledger {⟨2, Nat.prime_two⟩, p} τ y D b z h ∧ IsUnit b ∧ IsUnit h := by
  exact h.peak_proof τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
