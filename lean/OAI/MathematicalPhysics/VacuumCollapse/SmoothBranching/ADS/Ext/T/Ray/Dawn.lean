module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageChalice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Shiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame

/-!
# Quantum of storage on a private disk

Resonant optics (end of ADS ttorus).

Interface: given a prepared shell in a sharp class, produce
the island and the cut-down energy with its certificate at birth.
This will be used as one step of the calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Glide D Stage Stage.Scenario Bridge Fill.Birth

variable [Request] [Design] [Forecast] [Block] [Rule] [Script]
  [Aperture] [Silo.Vista] [Ext.Bell] [AlmanacTables]
  [Radii.Spec] [Ridge] [Loop]

namespace Rise

variable [Desk] [Desk.Compact] [Scenario]

abbrev w := today.x * c 75

abbrev date : Plate.Date := ⟨point.toSite, point.hall, point.almanac⟩

abbrev shell (G : Sky → OH) : Plate.FullFn K := fun z => (G 0 z).re

end Rise

class Dawn : Prop where
  dawn [Desk] [Desk.Compact] [Scenario] {j : Center} (h : Home j)
    (g : Chalice j (Gear.lamp j) (Gear.key j))
    (G : Sky → OH)
    (glint : (Fill.Birth.site j (Gear.lamp j)).Glint G)
    (frame : Prize.Frame Rise.w (1e6 * Rise.w) venue (Rise.shell G))
    (central : Plate.Central (Rise.shell G)) :
    ∃ H, Shiny Rise.date hall today H (Prize.read venue (Rise.shell G))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
