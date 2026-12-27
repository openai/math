module

public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocImpl
open Common

def DRWeights (A : Coeff) (a b : ℤ) : Prop :=
  ∀ p, (A.localRep p).DRWeights a b

def GoodAt (A : Coeff) (p : Nat.Primes) : Prop :=
  (A.localRep p).IsCris ∧
  ∀ ℓ, ℓ ≠ p → ∀ g ∈ localInertia ℚ_[p], (A.atPrime p ℓ).act g = 1

def RamBounded (A : Coeff) (p : Nat.Primes) : Prop :=
  ∃ r : ℝ, ∀ ℓ, ℓ ≠ p → ∀ g ∈ localUpper ℚ_[p] r, (A.atPrime p ℓ).act g = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocImpl
