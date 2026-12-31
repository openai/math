module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Broad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront

/-!
# Exposed optics

What we can say about the mixed plate around the top of the bridge, before
optical normalization in a year of the iteration. In year zero there is
also the stationary comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

public section
noncomputable section

open Stage Stage.Scenario Silo RSky ZoomCalc Filter

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Lamp]
  [Harbor.Shed] [Harbor.Morn]
  [D.Geo.Widget] [Relay.Loom] [Script] [Cast] [NomNow]

attribute [local instance] Scenario.calendar
open Calendar (slip)

class Light [TrayPlate] [MixPlate] : Prop where
  gain [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (slip 0).age ≠ 0 →
    Gain hall (slip 0) (fun v => (MixPlate.p v).H) (fun v => (TrayPlate.p v).H)
  broad [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (slip 0).age = 0 →
    Broad hall (slip 0) (fun v => (MixPlate.p v).H)
  vane [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → ∃ b : Vane,
      b.Clear Harbor.scenario (slip 0) (slip 1) hall (fun v => (MixPlate.p v).H) ∧
      ∀ v z, b.Awash v z →
        0.96 < current.through 31 v (AxK.polar (Vane.full Harbor.scenario z))
  blank [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → ∀ v, ∀ z ∈ Plate.slit,
      hall.Scan (slip 0).X 0.02 z.1 →
      0.088 ≤ hall.R z.1 → hall.R z.1 ≤ 0.245 →
      current.through 31 v z.1 ≤ 0.96 →
      (MixPlate.p v).S =ᶠ[nhdsZ z] 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
