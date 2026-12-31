module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-! Concatenating Euclidean coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d e : ℕ}

/-- Concatenate. -/
def append (x : X d) (y : X e) : X (d+e) :=
  Fin.append x y

/-- Project to the first `d` coordinates. -/
def fst (x : X (d+e)) : X d :=
  fun i => x (Fin.castAdd e i)

/-- Project to the last `e` coordinates. -/
def snd (x : X (d+e)) : X e :=
  fun j => x (Fin.natAdd d j)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X
