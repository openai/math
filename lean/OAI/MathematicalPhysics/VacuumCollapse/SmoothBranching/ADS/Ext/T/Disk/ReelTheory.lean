module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageChalice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gear

/-!
# The optics reel in the private birth year

For the private nominal metric we have, besides the general
`Kino` numerical estimates, sharp phase-cylinder structure to
guide the ray construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Glide Fill Fill.Birth Bridge Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Radii.Spec] [Ridge] [Loop] [Net]

class ReelTheory : Prop where
  plays [Desk] [Desk.Compact] [Scenario] (j : Center) :
    Home j → Chalice j (Gear.lamp j) (Gear.key j) →
    Plays (Gear.lamp j) (Belt.base (.disk j)) (nom (Gear.key j))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
