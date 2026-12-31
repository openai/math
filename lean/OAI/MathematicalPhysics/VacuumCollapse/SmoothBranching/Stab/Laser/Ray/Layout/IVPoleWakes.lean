module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.IVPoleClearance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Illumination
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReserve
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout

open Stabilization

/-!
# Sight reservation for passive rays

In planning the fake, reserve W (additional to the base web)
to ensure that rays near each passive central one can be
used at the deformed station for the joint illumination test.
-/

set_option autoImplicit false

public section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray.Layout

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Cal Ultra
open scoped Topology

class WakesAPI [Base] [Layout] [Laser.Plan] [Fill.Rim] [SiteCore] [Requested] : Prop where
  run {e} (he : Requested.valid e) :
    ∃ W, Optics.Reserve e W ∧
      ∀ {b : Hy Shell} {c ci}, HeaderLimit e.farm (cap false) b c ci (Base.show0 e).site.shell →
        Reserves b W → ∀ (i : Pole.Passive e.n) {p : Hy Sky},
          Near (𝓝 (spot e i)) p → Ev (Pigment.Exits e.farm b (p.t + duration e i) p)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout
