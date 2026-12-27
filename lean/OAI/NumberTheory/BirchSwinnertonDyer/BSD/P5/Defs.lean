module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ComparisonRapid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P5

open Common

def Enlarge (S₀ : Finset Nat.Primes) (E : Euler Nat.Primes)
    (Φ : Finset Nat.Primes → ℂ → ℝ) : Prop :=
  ∀ S : Finset Nat.Primes, S₀ ⊆ S → ∀ p ∉ S,
    Φ (insert p S) =ᵐ[volume] fun z => Φ S z + 2 * Real.log ‖E.D p z‖

def restore (E : Euler Nat.Primes) (φ : ℂ → ℝ) (S : Finset Nat.Primes) (z : ℂ) : ℝ :=
  φ z / 2 - Real.log ‖E.DS S z‖

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
