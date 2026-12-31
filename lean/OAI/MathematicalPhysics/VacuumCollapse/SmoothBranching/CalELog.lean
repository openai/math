module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Preparing tickets for the chamber merger

Common choices on the calibration seam:
* limiting reference station (`Cyl.station`);
* normalized tickets (`Issue`);
* local gauges in each chamber (`BiGauge`);
* radial margins and static core in E (`ECore`).

Here we fix also how the expansion prototype and its budgets
are calculated from the tickets (using `series`).
This is separate from choosing the shrinking prototype itself;
we prepare the Merger tests to fire on receipt of such a prototype
(`Prepared`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Merger Filter
open scoped Matrix.Norms.Elementwise

/-- Shrinking prototype yields the prototypes both sides. -/
@[instance_reducible]
def series (era : Era) (base : BaseStation) (issue : Issue)
    (proto : V 4 → Mat 4 4) : BiSeries :=
  letI := era
  letI := base
  letI := issue
  { proto
    e := fun n p => Issue.e (pageIndex n (cycle BaseStation.P (p 0))) p
    δ := fun n t => (Era.Y (pageIndex n (cycle BaseStation.P t)) ^ 4)⁻¹ }

namespace Cal

/-- The schedule requirements on the shrinking prototype itself. -/
structure ProtoTrack [Era] [BaseStation] [Issue] [Target] [BiSeries]
    [Interior.Scene] : Prop where
  wave : ∀ᶠ n in atTop, Interior.Scene.h n = Era.h n
  q_pos : 0 < Interior.Scene.q
  track : ∃ a : ℝ, 0 < a ∧ ∀ p : V 4, rad (sp p) < 0.1304 →
    TendsCAt order2 atTop
      (fun n q => (Era.h n ^ a)⁻¹ • (BiSeries.i n q - Issue.i n q)) 0 p

structure Prepared [Target] [Era] [BaseStation] [Issue] [BiGauge] [ECore] : Prop where
  base : BaseOK
  iBase : IBase
  eBase : EBase
  compatible : Compatible
  schedule : ∀ [Interior.Scene] (proto : V 4 → Mat 4 4),
    letI := series inferInstance inferInstance inferInstance proto
    ProtoTrack → OnSchedule

open Ultra

/-- Shared records in the calibration proof. -/
class ELog where
  base : Hy BaseStation
  gauge : Hy BiGauge
  core : Hy ECore
  issue : Hy Issue
  pin : Hy PinChoice

namespace ELog

variable [ELog]

def prepared [Target] (era : Hy Era) : Prop :=
  Ev (fun [UIdx] => @Prepared _ era base issue gauge core)

def closedZone : Prop := Ev (fun [UIdx] => @ClosedZone base gauge core)

def stopCore : Prop := Ev (fun [UIdx] => @StopCore core)

end ELog
end Cal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
