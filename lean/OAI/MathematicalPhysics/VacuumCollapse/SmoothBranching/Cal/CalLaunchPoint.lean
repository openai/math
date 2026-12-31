module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ILog

/-!
# Launch splice readiness after calibration

Calibration gives chambers and prototypes. After passing to a classical
representative, we will allow any compatible launch base slice that can
serve an exterior reaching both the crease (or regular horizon) region and
the quiet lids. `LaunchPoint` says that the candidate is ready to seed launches,
even before choosing such a slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section

open Ultra

class LaunchPoint [Target] [Device] [Running] [ELog] [ILog] : Prop where
  ev : Ev (fun [_] => @Launch.ReadyToSplice _ ELog.base ELog.gauge ILog.series ILog.scene)

/-- Cost rule for launch readiness, after selecting the working station.
Like `Launch.GaugeLaw.launch` with the patch proximity discharged. -/
def SeamRule [Target] [BaseStation] (cost : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ [BiGauge] [BiSeries] [Interior.Scene],
    Launch.SeamLow →
    ∀ D, Launch.SeamHigh D (cost Interior.Scene.j0 Interior.Scene.q D) →
      Launch.ReadyToSplice

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
