module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam

/-!
# Calibration log: shrinking prototype and interior service

Package completed interior launch theory and the precision and comparison
properties of its prototype. `ReadyI` is the purely classical part. We also
include some external facts: scene cost and launch seam tests to arbitrarily
high standard precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param

structure ReadyI [Target] [Era] [BaseStation] [Issue] [BiGauge] [BiSeries]
    [Interior.Scene] [Interior.Service] : Prop where
  api : Interior.API
  iSeries : Merger.ISeries
  track : ProtoTrack
  seam : Launch.SeamLow

class ILog where
  proto : Hy (V 4 → Mat 4 4)
  scene : Hy Interior.Scene
  service : Hy Interior.Service

@[instance_reducible]
def ILog.series [Device] [Running] [ELog] [ILog] : Hy BiSeries :=
  SmoothBranching.series ⟨cal, inferInstance⟩ ELog.base ELog.issue proto

class IReport [Target] [Device] [Running] [ELog] [ILog] : Prop where
  ev : Ev (fun [_] => @ReadyI _ ⟨cal, inferInstance⟩ ELog.base ELog.issue ELog.gauge ILog.series
    ILog.scene ILog.service)
  high : ∃ D : Hy ℕ, Std YY D ∧ ∀ Q : Hy ℕ, Std YY Q →
    Ev (fun [_] => @Launch.SeamHigh ELog.base ELog.gauge ILog.series ILog.scene D Q)
  j0 : Std YY ILog.scene.j0
  q : Std YY ILog.scene.q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
