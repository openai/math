module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherContract

/-!
# Wall launch in an assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Factory] [Grain]

/-- The factory pencils are indeed used. -/
class Casting [PiecerAll] : Prop where
  cast : Factory.studio.cast

/-- Margins for the wall. -/
class Credit [Margin] : Prop where
  booked : Factory.booked
  small : Margin.ceiling ≤ Grain.p

/-- Access to wall pencils. -/
theorem launching
    [Margin] [Credit]
    [Aperture] [Silo.Vista] [Bell] [Rider] [Broker]
    [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}
    (h : p.OK) : Lease Factory.studio p :=
  Broker.lease Credit.booked h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
