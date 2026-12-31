module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue

/-!
# Flight chart

Label by comoving patch positions, even away from the tail.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil

variable {c : Source.Config} {j : Job c} (v : Venue j)

/-- From (representative time, ζ label) to representative aligned event. -/
def fly (i : j.Id) (z : Pt) : Pt :=
  (j.beam i).a.fire j.G ((v.sail i).load (X.tail z)) (z 0)

/-- Inverse off vertices. -/
def map (i : j.Id) (p : Pt) : Pt :=
  X.cons (p 0) ((v.sail i).store ((j.beam i).dec p))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
