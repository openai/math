module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Sphere
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen

/-!
# Raw site existence in the periodic, strict-edge variant

Interface for Core calibration. A stronger version would allow
requests at an early nonstandard level. The mission `Etude Q χ` here has
standard parameters; this suffices since it only concerns angular dynamics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.Cal SmoothBranching.Sphere

class CoreSphereAPI [SiteCore] : Prop where
  raw (Q : Stat.Target) (χ : Challenge) :
    Ev (∃ φ : Farm, φ.θ = Param.turf ∧ φ.zone.crease = false ∧ φ.zone.pinned = false ∧
      φ.zone.objective = Etude Q χ ∧ Crossing (giant 500) φ ∧ Attach.Anchored φ.zone φ.anchor)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
