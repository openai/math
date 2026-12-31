module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.BulkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen

/-!
# Expansion bulk readiness from a stationary duet

Use with an edge of the site duet from calibration, senders clear
on the pre region. No restriction on edge recurrence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open SmoothBranching.BaseStation SmoothBranching.ECore SmoothBranching.Merger SmoothBranching.World SmoothBranching.Cal

class BulkProviderAPI [SiteCore] [SiteData] [Cusp.Engine] : Prop where
  ready [Target] [Plus] [bs : BaseStation] [BiGauge] [ECore] [BaseOK] [EBase]
      {env : Env} {laser : Bool} {s : Stab.Show env.θ} {h : Geometry.Sheet} {T : ℝ} :
    Stab.Duet env laser s →
    bs = Cyl.station s.site.p s.site.g →
    BiGauge.e = s.east.localS.uncurry →
    Γ = h.extGraph →
    h.Edge e rim stop →
    (∀ x ∈ K, x ∉ s.east.senders) →
    reserve Target.r ≤ Plus.j →
    T ∈ Set.Ioc 0 P →
    (∀ (n : ℤ) x, rad x = 1 →
      Listen.cost e h (-(n * T)) (-(((n + 1 : ℤ) : ℝ) * T)) x ∈
        Set.Icc 1 (T / (4 * Plus.j))) →
    BulkReady

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
