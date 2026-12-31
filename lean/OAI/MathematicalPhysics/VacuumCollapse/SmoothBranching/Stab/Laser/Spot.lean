module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.TakeAPI

/-!
# Basic information on the spot at which the lasers go in

A small shortcut for properties of the shrinking chamber at the
pre-laser station (rendered, in the base scale).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

public section

open Port.Control.Base

class Spot [Port.Control.Base] [Requested] [Cusp.Engine] : Prop where
  on {e} : Requested.valid e → (show0 e).On
  off {e} : Requested.valid e → (show0 e).k = 0
  built {e} : Requested.valid e → Page.Built e.θ (show0 e).tape

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
