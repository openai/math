module

public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocImpl.LocalImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
namespace BSD.P4.Coeff

/-- All local coefficient-prime representations are de Rham (in the potentially
semistable sense of [Weights](../MatRep/Weights.lean))
with pole weights between `a` and `b`, inclusive. -/
def DRWeights (_A : Coeff) (_a _b : ℤ) : Prop := by
  exact LocImpl.DRWeights _A _a _b

/-- Crystalline for `ℓ = p`, unramified for `ℓ ≠ p`. -/
def GoodAt (_A : Coeff) (_p : Nat.Primes) : Prop := by
  exact LocImpl.GoodAt _A _p

/-- Uniform upper ramification bound at `p` for `ℓ ≠ p`. -/
def RamBounded (_A : Coeff) (_p : Nat.Primes) : Prop := by
  exact LocImpl.RamBounded _A _p

/-- Low primary local conditions. -/
structure Effective (A : Coeff) : Prop where
  drWeights : A.DRWeights 0 1
  eventually_goodAt : ∀ᶠ p in cofinite, A.GoodAt p
  ramBounded : ∀ p, A.RamBounded p

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
