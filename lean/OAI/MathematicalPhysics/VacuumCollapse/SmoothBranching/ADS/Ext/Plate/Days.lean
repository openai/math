module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Date records for a stage

When making a checkpoint for plates we'll use two dates of the
calendar, for the stage itself and for its destination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast]

/-- Trivial marker. -/
theorem Marker.one [Zoom] {w : ℝ} {a : Hall K} {y : Slip} (hw : 0 ≤ w) :
    Marker w a y (fun _ => 1) where
  regular := {
    nonneg := hw
    conic := fun _ _ _ => rfl
    hol := fun _ _ => Hol.const 1
    lifts := LiftsOn.const 1
    paid := fun _ _ => Price.one.mono (neg_nonpos.mpr hw) }
  time := fun _ _ _ _ => rfl
  spin := fun _ _ _ _ => rfl

variable [Block]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Script]
  [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev day0 : Date := ⟨point.toSite, point.hall, point.almanac⟩
abbrev day1 : Date := ⟨point.toSite, point.hall, point.next.almanac⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
