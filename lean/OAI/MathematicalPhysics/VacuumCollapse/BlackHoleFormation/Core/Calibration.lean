module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.BulkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Walk
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LawSourceCandidate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.RunContinuity

/-!
# Calibration interface for the collapsing core

We can build a base station together with a family of interior chamber
services. Each service, as we launch closer and closer to its own
reference data, has uniform long-time behavior including an echo. The
exterior station geometry is also arranged: a particularly lively
horizon, robust in a high but finite topology. And we have preparations
for launching and marrying to the outside.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

public section
open SmoothBranching

/-- Inventory upon calibration, before choosing the common stride. -/
@[expose] def Calibrated [Target] [Candidate] (P : Prop) :=
  ∀ [BaseStation] [BiGauge] [ECore] [Attach.Setup]
    [BiSeries] [Interior.Scene] [Interior.Service] [Refrain] [Plus],
  ∀ [BaseOK] [Merger.IBase] [Merger.EBase] [Merger.Compatible] [Merger.ClosedZone]
    [Level] [PlaysEtude] [BulkReady] [Emit.Setup]
    [Attach.SetupBasic] [Attach.PlacementBasic] [Attach.RollSupport] [Attach.RoundCase]
    [ExitAccess] [LocalAPI] [Interior.RunContinuity] [Launch.ReadyToSplice], P

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
