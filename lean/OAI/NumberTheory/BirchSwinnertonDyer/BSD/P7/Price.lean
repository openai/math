module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Arena
public import Mathlib.Algebra.Order.BigOperators.Expect


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
open SharedCat
open scoped BigOperators

section
variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
variable {ι : Type*} [Fintype ι]

def objective (h t : ℝ) (K : ι → ℝ → X) (U : X) : ℝ :=
  (h - t) * dirDist ⊤ U + 𝔼 i, ∫ s in -h..h, dirDist U (K i s)

/-- Activation cost, level t in [-h,h]. -/
def cost (h t : ℝ) (K : ι → ℝ → X) : ℝ :=
  ⨅ U, objective h t K U

end

universe u

/-- Joint readings by source side. -/
def Arena.bySide {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {α : Type} {n : ℝ} (A : Arena X α n) (h : ℝ) {I Y : Type} [Fintype Y]
    (S : I × Y → X) (o : I × Y → Obs α) (i : I) : ℝ → A.Z :=
  A.reading h (fun y => S (i,y)) (fun y => o (i,y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
