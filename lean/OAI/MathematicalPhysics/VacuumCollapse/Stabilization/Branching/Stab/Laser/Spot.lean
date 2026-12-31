module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Basic information on the spot at which the lasers go in

A small shortcut for properties of the shrinking chamber at the
pre-laser station (rendered, in the base scale).
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab

open Port.Control.Base

class Spot [Port.Control.Base] [Requested] [Cusp.Engine] : Prop where
  on {e} : Requested.valid e → (show0 e).On
  off {e} : Requested.valid e → (show0 e).k = 0
  built {e} : Requested.valid e → Page.Built e.θ (show0 e).tape

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
