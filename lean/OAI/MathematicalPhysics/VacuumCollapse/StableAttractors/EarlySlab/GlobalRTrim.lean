module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Fold

/-!
# Trimming the early piece: Q0 fold geometry

Here we relate the rounded corner and the first part of the fold to the
early coordinates y. The closed first piece (`trim`) ends at this fold.
It contains `strip`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Global.Q

/-- Rounded minimum; fold level. -/
def μ (y : X 4) := Fold.height (t y) (y 0)

/-- s continued off the fold. -/
def sCoord (y : X 4) := (t y - Fold.r0) - y 0

/-- z continued off the fold. -/
def label (y : X 4) := (2 + sCoord y) • ang (X.tail y)

def foldCoord (y : X 4) : X 4 := X.cons (μ y) (label y)

/-- Inverse to `foldCoord`, used near fold points of early label
(`-.95 < s ≤ .01`). -/
def unfoldCoord (x : X 4) : X 4 :=
  let z := X.tail x
  X.cons (x 0 + Fold.tau z) ((2 * x 0 + Fold.r z) • ang z)

variable (E : EarlySlab)

/-- Through CH, up to μ=0 or the point of tangency with the initial face. -/
def trimSet : Set (X 4) :=
  {y | 0 ≤ y 0 ∧ μ y ≤ 0 ∧ sCoord y ≤ Fold.width ∧ 0 ≤ E.gap y}

abbrev trim : ST := ST.coord E.trimSet E.g orient

/-- s at the horizon crossing. -/
def sEdge (θ : X 3) := Fold.r0 - E.cap Fold.r0 θ

/-- Whole fold through CH, from sEdge through the initial tail
(parameterized by z). -/
def face : Set (X 3) := {z | E.sEdge (ang z) ≤ Fold.s z}

/-- The part used to identify points. -/
def seam : Set (X 3) := {z | z ∈ E.face ∧ Fold.s z ≤ Fold.width}

/-- Data induced in E on the first part (at least through s≤.01). -/
def foldData := induced Fold.early E.g orient

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab
