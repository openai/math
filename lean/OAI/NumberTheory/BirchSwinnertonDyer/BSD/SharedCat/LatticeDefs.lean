module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

/-- A real length function on a lattice. -/
structure IsSize {X : Type*} [Lattice X] [BoundedOrder X] (s : X → ℝ) : Prop where
  bot : s ⊥ = 0
  strictMono : StrictMono s
  modular (x y : X) : s (x ⊓ y) + s (x ⊔ y) = s x + s y

/-- A lattice with length and the associated gap metric.

Typical hypotheses are
```lean
variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
-- or, in the complete case:
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
``` -/
class LengthLattice (X : Type*) [Lattice X] [BoundedOrder X] [MetricSpace X] where
  /-- The length on the lattice. -/
  size : X → ℝ
  isSize : IsSize size
  dist_eq (x y : X) : dist x y = size (x ⊔ y) - size (x ⊓ y)

export LengthLattice (size)

variable {X : Type*} [Lattice X] [BoundedOrder X]

/-- The directed distance `D(x,y)`, measuring failure of `x ≤ y`. -/
def dirDist [MetricSpace X] [LengthLattice X] (x y : X) : ℝ :=
  size x - size (x ⊓ y)

/-- The gap metric constructed from length data. -/
@[instance_reducible]
def IsSize.metricSpace {s : X → ℝ} (hs : IsSize s) : MetricSpace X where
  dist x y := s (x ⊔ y) - s (x ⊓ y)
  dist_self x := by simp
  dist_comm x y := by rw [inf_comm x, sup_comm x]
  dist_triangle x y z := by
    -- Two directed triangle inequalities from one valuation identity
    have h₁ : x ⊓ y ⊓ (y ⊓ z) ≤ x ⊓ z := inf_le_inf inf_le_left inf_le_right
    have h₂ : (x ⊓ y) ⊔ (y ⊓ z) ≤ y := sup_le inf_le_right inf_le_left
    linarith [hs.modular (x ⊓ y) (y ⊓ z), hs.strictMono.monotone h₁,
      hs.strictMono.monotone h₂, hs.modular x z, hs.modular x y, hs.modular y z]
  eq_of_dist_eq_zero {x y} h := by
    apply inf_eq_sup.mp
    by_contra hne
    have hlt := hs.strictMono (lt_of_le_of_ne (inf_le_left.trans le_sup_left) hne)
    exact hlt.ne (sub_eq_zero.mp h).symm

/-- Length lattice structure using `IsSize.metricSpace`. -/
@[instance_reducible]
def IsSize.lengthLattice {s : X → ℝ} (hs : IsSize s) :
    letI := hs.metricSpace
    LengthLattice X :=
  letI := hs.metricSpace
  ⟨s, hs, fun _ _ => rfl⟩

/-- Equip a bounded lattice with a complete lattice structure, retaining the original
finite operations definitionally. -/
@[instance_reducible]
def completeOfLubs (h : ∀ s : Set X, ∃ x, IsLUB s x) : CompleteLattice X where
  __ := (inferInstance : Lattice X)
  __ := (inferInstance : BoundedOrder X)
  sSup s := (h s).choose
  sInf s := (h (lowerBounds s)).choose
  isLUB_sSup s := (h s).choose_spec
  isGLB_sInf _ := isLUB_lowerBounds.mp (h _).choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
