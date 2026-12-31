module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.Milestone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff

/-!
# Routes from the bay

Paths available through the arch give paths by concatenation for our own
layers and then later layers. Here are the arch hand-off guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart

open Zinc Silo Jetty

variable [Request] [Design] [Forecast] [Block]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom]

structure Seam [Zoom] (c : Coupon) (x : KV 4) : Prop where
  dawn : c.y.slip.age = 0 → c.dw = 1 → ∀ v, x ∈ (dawnCourse c v).reach 5
  renew (v A δ : K) : A ∈ Icc 10 12.5 → δ ∈ Ioc 0 (c.y.hall.d ^ s 700) →
    x ∈ (returnCourse c v A δ).reach 5

variable [Aperture] [Vista] [Bell] [Rider]

class Paths : Prop where
  ready [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ {x}, Front a.b x →
      gap a.b x ≤ 1e4 * stripe a.b.hall → Seam a.coupon x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay
