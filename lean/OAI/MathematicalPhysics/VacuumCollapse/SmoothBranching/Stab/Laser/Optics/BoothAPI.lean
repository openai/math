module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Requested

/-!
# Readings at the base of the campaign

The choices, made after lane clearance, are valid for rendering.
See Ho2, Xo2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false

@[expose] public section

open Port.Control.Base

class BoothAPI [Requested] [Port.Control.Base] [Booth] : Prop where
  keyed {e} : Requested.valid e → Keyed e (show0 e).site (Booth.cmd e)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
