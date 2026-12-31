module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Readings at the base of the campaign

The choices, made after lane clearance, are valid for rendering.
See Ho2, Xo2.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab

open Port.Control.Base

class BoothAPI [Requested] [Port.Control.Base] [Booth] : Prop where
  keyed {e} : Requested.valid e → Keyed e (show0 e).site (Booth.cmd e)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
