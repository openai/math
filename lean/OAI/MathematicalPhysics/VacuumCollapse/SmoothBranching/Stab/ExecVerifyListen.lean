module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Access to slots and steering

Companion of `TicketAccess`, for other outputs (Vq, Vs).
The field evaluations there are needed already to discuss formulas not
using the full slot type.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

open Ultra Param Feas CPU
open scoped FastInstances

variable [Cal.Device] [Cal.Program] [Bench] [Display] [Stock]

class Listen : Prop where
  slots [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
    {t : Var ℝ} (ht : Comp (plan p) W t) :
    Comp (plan p) W (Display.slots (factory q) turf t)
  knobs [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
    (i : Hy Hb.Knob) :
    Comp (plan p) W ((Display.cmd (factory q)).knobs i)

namespace Req.Feasible
export Listen (slots knobs)
end Req.Feasible

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
