module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold

/-!
# Laser path through the wedge

After gluing the interior and exterior expansions and realizing at the
designated frequency, we have a laser approximation on the whole wedge
(Hl). Here we expose the persistent path and wedge view.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture

set_option autoImplicit false

@[expose] public section

open Ultra

class Data [Keys] where
  band (e : Cal.Env) : Arc e (Band e.θ)
  view (e : Cal.Env) : Hy (Cue e → Wedge.View)

export Data (band view)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture
