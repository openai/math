module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Impl

open Common

def ramCut (A : Primary) (p : Nat.Primes) : ℝ :=
  Classical.epsilon fun r => ∀ ℓ, ℓ ≠ p → ∀ g ∈ localUpper ℚ_[p] r,
    (A.obj.atPrime p ℓ).act g = 1

def edgeExtra (A : Primary) (p : Nat.Primes) : ℝ :=
  max (A.obj.localRep p).fee (ramCut A p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Impl
