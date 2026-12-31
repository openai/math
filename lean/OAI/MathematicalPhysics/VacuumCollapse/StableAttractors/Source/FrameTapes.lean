module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts

-- internal

/-!
# Reading the frame dynamics from the metric tape

Definitions. The center time may be taken to be zero; correctness
and smoothness (dependence on the tape and other arguments) in Motion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section
noncomputable section

open Cyl

variable {c : Config}

/-- Pose velocity from the spatial metric tape. -/
def poseVelTape : Tape (Fin 3) (Mat 4) (c.N+1) → Rates → Pose c → Pose c := /-impl-/
  fun b v z => poseVel (b.evalAt z.center) v z

/-- Frame velocity from the metric tape. -/
def frameVelTape : Tape (Fin 4) (Mat 4) (c.N+1) → Rates → Frame c → Frame c := /-impl-/
  fun b v z => frameVel (b.evalAt (z.1.event 0)) v 0 z

/-- Coefficient from the metric tape. -/
def coeffTape : Tape (Fin 4) (Mat 4) (c.N+2) → Rates → Frame c → Frame c →L[ℝ] Frame c := /-impl-/
  fun b v z => z.coeff (b.evalAt (z.1.event 0)) v 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
