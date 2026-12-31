module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain

/-!
# Projection convention

Use the ambient scale `Y` throughout. For domain spaces post-compose
with a projection.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary

set_option autoImplicit false

open Torus

variable {ι : Type}

/-- Domain projection determined by a cover valid on the given domain. -/
def proj (b : Boundary) (c : ConeCover 3) (d : Set (X 3)) :
    State ι → State ι :=
  match b with
  | .out => State.map (c.extend d)
  | .supp => State.map (c.trim d)

/-- Cell of this is the open outflow side. Use the outflow condition (also paraproduct
sampling) there, in either regime. -/
def side (b : Boundary) (d : Set (X 3)) : Set (X 3) :=
  match b with
  | .out => d
  | .supp => outside d

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
