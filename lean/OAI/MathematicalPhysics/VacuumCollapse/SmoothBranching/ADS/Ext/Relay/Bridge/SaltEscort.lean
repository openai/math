module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff

/-!
# Calling an escort

From the bridge we want to clear a particular corridor for routing
out of the wall layer. Here is the interface at events.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section

open ZoomCalc Silo Jetty

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Zinc.Iron]

def ended [Zoom] (h : Hall K) (x : KV 4) :=
  Wall.white h x ∧ 0.4 ≤ Wall.lat x ∧ Wall.lat x ≤ 0.45 ∧ h.R x ≤ Wall.ridge x - 0.0001

structure Solution [Zoom] (c : Coupon) : Prop where
  dawn : c.y.slip.age = 0 → c.dw = 1 → ∀ v {x},
    ended c.y.hall x → x ∈ (dawnCourse c v).before 8
  renewal : ∀ v A δ, A ∈ Set.Icc 10 12.5 → δ ∈ Set.Ioc 0 (c.y.hall.d ^ s 700) →
    ∀ {x}, ended c.y.hall x → x ∈ (returnCourse c v A δ).before 8

variable [Aperture] [Vista] [Bell] [Rider]

class Escort : Prop where
  get [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Solution s.coupon

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
