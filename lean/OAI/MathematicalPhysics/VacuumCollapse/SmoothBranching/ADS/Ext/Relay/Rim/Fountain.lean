module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff

/-!
# Paths from cap penetration

A wet point (see `Ripple`) can be handled already
at the cap layer for travel paths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Jetty Silo Stage

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Zinc.Iron]
variable [Aperture] [Vista] [Bell] [Rider]

structure Flows [Zoom] (c : Coupon) : Prop where
  dawn : c.y.slip.age = 0 → c.dw = 1 → ∀ v {x}, Wet c.y.hall x →
    x ∈ (dawnCourse c v).reach 3
  renewal (v A δ : K) : A ∈ Set.Icc 10 12.5 → δ ∈ Set.Ioc 0 (c.y.hall.d ^ s 700) →
    ∀ {x}, Wet c.y.hall x → x ∈ (returnCourse c v A δ).reach 3

class Fountain : Prop where
  flows [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {y : Stagebill} :
    p.OK → y.OK p → Flows y.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
