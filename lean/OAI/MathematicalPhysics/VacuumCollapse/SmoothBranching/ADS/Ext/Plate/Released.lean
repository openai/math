module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Mark

/-!
# Reading the checkpoint after it is written

Real reconstruction rule and markers, matched with the outgoing plate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [AlmanacTables]

class Released [Gallery] [Script] [Cast] [Written]
    [Room.FarMark] [RSky.Mark] [OutPlate] : Prop where
  image [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Image day1 Written.new OutPlate.p Room.FarMark.far RSky.Mark.sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
