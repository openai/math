module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Buyer

/-!
# Handing off the main startup solution

The preliminary solution has to meet rather strong buyer requirements:
these concern equations and optics of the actual first stage, not just
a synthetic call. After accepting it for the main lane, we can turn to
the depth improvement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo
variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- The startup bed, energies and wave program. -/
class Banner where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K
  f [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Coat K KC

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Plate.Rules]
variable [T.Glide.Early] [RSky.Lamp] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Banner]

attribute [local instance] Scenario.calendar

class Welcome : Prop where
  buyer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → (Calendar.slip 0).age = 0 →
      D.Tail.Buyer Banner.g Banner.p Banner.f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
