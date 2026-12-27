module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# Far pair predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard
open Common

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K] [Places K]

def SafeForm (f : ι → K) (x : PS.Point ι K) : Prop :=
  ∀ a, x.Coords a → f ⬝ᵥ a ≠ 0

/-- Numerical bound: g/h is small at x, at scale δ. -/
def Sharp (v : IPlace K) (δ : ℝ) (x : PS.Point ι K) (g h : ι → K) : Prop :=
  ∀ a, x.Coords a →
    100 * v.abs (g ⬝ᵥ a) ≤ v.abs (h ⬝ᵥ a) ∧
      ∀ i, δ * v.abs (a i) ≤ v.abs (h ⬝ᵥ a)

def Separators {S : Type} (v : IPlace K) (δ : ℝ) (x y : S → PS.Point ι K)
    (source target : S → Prop) : Prop :=
  ∃ g h : ι → K,
    (∀ i, v.abs (g i) ≤ 3) ∧ (∀ i, v.abs (h i) ≤ 3) ∧
    (∀ s, SafeForm g (x s)) ∧ (∀ s, SafeForm g (y s)) ∧
    (∀ s, SafeForm h (x s)) ∧ (∀ s, SafeForm h (y s)) ∧
    (∀ s, source s → Sharp v δ (x s) h g) ∧
    (∀ s, target s → Sharp v δ (y s) g h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
