module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Layer payments for paths, at events
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false

@[expose] public section

open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Loom] [PiecerAll] [Zinc.Iron]

/-- All path obligations: overlaps; also, through the wall layer,
routing to waste. -/
def Unloads [Zoom] (c : Coupon) (r : Role) : Prop :=
  pass c.y r ∧
  (r.rank ≤ 8 →
    (∀ v A δ, A ∈ Set.Icc 10 12.5 → δ ∈ Set.Ioc 0 (c.y.hall.d ^ s 700) →
      Colony c v A δ r) ∧
    (c.y.slip.age = 0 → c.dw = 1 → ∀ v, Sparks c v r))

variable [Aperture] [Vista] [Bell] [Rider]

abbrev Paid (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill},
    p.OK → s.OK p → Unloads s.coupon r

class RimPaid : Prop where
  paid : Paid .rim

class FlyPaid : Prop where
  paid : Paid .fly

class ArcPaid : Prop where
  paid : Paid .arc

class BridgePaid : Prop where
  paid : Paid .bridge

class MatePaid : Prop where
  paid : Paid .mate

class WallPaid : Prop where
  paid : Paid .wall

class PolePaid : Prop where
  paid : Paid .pole

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
