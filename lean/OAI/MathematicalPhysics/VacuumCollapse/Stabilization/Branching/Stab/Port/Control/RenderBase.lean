module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Render at selected base
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

class RenderBaseAPI [Stage] [Laser.Requested] [Base] : Prop where
  rendered {e : Cal.Env} (he : Laser.Requested.valid e) :
    Rendered e false (Base.show0 e)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
