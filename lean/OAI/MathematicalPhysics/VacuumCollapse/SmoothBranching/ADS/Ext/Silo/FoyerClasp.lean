module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap

/-!
# Milestone coat contracts

Which ordinary programs we get at the year endpoints (including
rendering), and a pledge about them for use in the passes.
For criteria see `PreClasp`, `PreDrive`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [RSky.Lamp]
variable [Script] [Cast]

attribute [local instance] Scenario.calendar

/-- Tray coat criteria. -/
class ClaspTray [NomNow] [CoatStore] [TrayCoat] : Prop where
  pre [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : PreClasp current id TrayCoat.f
  static [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (Calendar.slip 0).age ≠ 0 → ∀ v, TrayCoat.f v = TrayCoat.f 0
  ink [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (Calendar.slip 0).age ≠ 0 → ∀ v i, i ∈ cells hall.lane .full →
      (TrayCoat.f v i).Renders (CoatStore.coat point Hand.old i)

/-- Pledge for use in the passes. -/
class ClaspDrive [NomNow] [TrayCoat] : Prop where
  pre [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : PreDrive current TrayCoat.f

/-- Outgoing coat criteria. -/
class ClaspOut [NomNext] [OutCoat] : Prop where
  pre [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    PreClasp ahead (fun _ => 0) (fun _ => OutCoat.f)

/-- Real programs on the outgoing side. -/
class ClaspSeal [OutCoat] [CoatStore] [Written] : Prop where
  ink [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∀ i, i ∈ cells hall.lane .full →
      (OutCoat.f i).Renders (CoatStore.coat point.next Written.new i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
