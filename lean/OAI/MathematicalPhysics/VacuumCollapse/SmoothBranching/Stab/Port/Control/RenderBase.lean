module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Stage

/-!
# Render at selected base
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false

@[expose] public section

class RenderBaseAPI [Stage] [Laser.Requested] [Base] : Prop where
  rendered {e : Cal.Env} (he : Laser.Requested.valid e) :
    Rendered e false (Base.show0 e)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
