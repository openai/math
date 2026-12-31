module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Fork

/-!
# Calibration extraction: both chambers and expanding prototypes

The shrinking prototype isn't fixed here yet; instead `ReadyE` via
`Prepared` allows combining later with it by tracking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open Merger Filter
open scoped Matrix.Norms.Elementwise ContDiff

structure ReadyE [Target] [Era] [BaseStation] [Issue] [BiGauge] [ECore]
    (crease : Bool) : Prop where
  prepared : Prepared
  closedZone : crease = false → ClosedZone
  stopCore : crease = true → StopCore
  period : BaseStation.P = Era.cal.P
  limit : ∀ p : V 4, rad (sp p) < 0.1324 →
    TendsCAt (reserve Target.r) atTop Issue.i BaseStation.i p
  sliced : ∀ p : V 4, rad (sp p) < 0.1324 → Sliced (BaseStation.i p)
  smooth : ContDiff ℝ ∞ BiGauge.i

open Ultra

class EReport [Target] [ELog] [Device] [Running] [Fork] : Prop where
  ev : Ev (fun [UIdx] =>
    @ReadyE _ era ELog.base ELog.issue ELog.gauge ELog.core Fork.crease)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
