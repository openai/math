module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocImpl.LocalImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common

variable {A : Coeff} {a b : ℤ} {p : Nat.Primes}

theorem drWeights_iff : A.DRWeights a b ↔ ∀ q, (A.localRep q).DRWeights a b := by
  rfl

theorem goodAt_iff :
    A.GoodAt p ↔ (A.localRep p).IsCris ∧
      ∀ ℓ, ℓ ≠ p → ∀ g ∈ localInertia ℚ_[p], (A.atPrime p ℓ).act g = 1 := by
  rfl

theorem ramBounded_iff :
    A.RamBounded p ↔
      ∃ r : ℝ, ∀ ℓ, ℓ ≠ p → ∀ g ∈ localUpper ℚ_[p] r, (A.atPrime p ℓ).act g = 1 := by
  rfl

theorem DRWeights.localRep (h : A.DRWeights a b) (q : Nat.Primes) :
    (A.localRep q).DRWeights a b :=
  drWeights_iff.mp h q

theorem GoodAt.isCris (h : A.GoodAt p) : (A.localRep p).IsCris :=
  (goodAt_iff.mp h).1

theorem GoodAt.unram (h : A.GoodAt p) {ℓ : Nat.Primes} (hℓ : ℓ ≠ p)
    {g} (hg : g ∈ localInertia ℚ_[p]) :
    (A.atPrime p ℓ).act g = 1 :=
  (goodAt_iff.mp h).2 ℓ hℓ g hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
