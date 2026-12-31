module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Reference estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

public section

open Ultra

class ReferenceAPI : Prop where
  bounds (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern) :
    Pattern.Canon w.toLoc b P → RefBounds w.toLoc b P

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
