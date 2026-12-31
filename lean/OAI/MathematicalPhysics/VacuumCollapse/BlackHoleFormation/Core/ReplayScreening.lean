module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.RunContinuity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge

/-!
# Extracting an interior service

End of calibration as regards the interior chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
public section

open SmoothBranching

open SmoothBranching.Interior SmoothBranching.Ultra

/-- Existence of classical interior data ready for launch splice. -/
@[expose]
def HasReplay [Target] [BaseStation] [BiGauge] : Prop :=
  ∃ (_ : BiSeries) (_ : Scene) (_ : Service) (_ : Refrain),
    LocalAPI ∧ RunContinuity ∧ Launch.ReadyToSplice

class Screening [Target] [Anchor] : Prop where
  ev : Ev (fun [_] => @HasReplay _ Anchor.base Anchor.gauge)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
