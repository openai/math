module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

/-!
# Laser path through the wedge

After gluing the interior and exterior expansions and realizing at the
designated frequency, we have a laser approximation on the whole wedge
(Hl). Here we expose the persistent path and wedge view.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
open SmoothBranching.Ultra

class Data [Keys] where
  band (e : Cal.Env) : Arc e (Band e.θ)
  view (e : Cal.Env) : Hy (Cue e → Wedge.View)

export Data (band view)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
