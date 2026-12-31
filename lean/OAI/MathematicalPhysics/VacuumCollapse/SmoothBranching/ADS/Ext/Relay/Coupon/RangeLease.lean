module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel

/-!
# Improved widths for relay geometry

Hypotheses for accessing one set of motion estimates on a pair of years
(which can coincide). They concern extra regularity of the nominal
metrics, or additional guarantees specific to the very first year.

* `Upper`: for the upper sweeps
* `Lower`: for the lower sweep and lower chamber
* `Fresh`: for the opening polar and top chambers

See also `Weft` and `Seal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Room.CapStage

variable [Request] [Design] [Forecast] [Block] [Zoom]

variable (c : Coupon)

abbrev face [Grain] [Loom] [Facia] (μ : K) (P : Panel) :=
  P.face Grain.p c.dw μ c.pair c.y c.z

/-- Extra width and equatorial hypotheses on the metric
for each day in an upper sweep. -/
structure Upper (μ : K) : Prop where
  sharp (d) : SharpSun c.dw c.y.hall.s μ (c.day d).nom
  extra (d x) (h : 0.075 ≤ c.y.hall.R x) (v) :
    Hol (Function.uncurry (c.day d).nom) (disc (feeSpace c.dw) (v, x))
  top (d) : DawnTop c.dw c.y.hall.d c.y.hall.m c.y.hall.s (c.day d).nom

/-- Extra width needed in the lower sweep. -/
structure Lower [Grain] : Prop where
  fixed (d v) : (c.day d).ledger v = (c.day d).ledger 0
  warm (d x) (h : belt 0.385 x) (l : hood (K.real Grain.p) 0.625 x) (v) :
    Hol (Function.uncurry (c.day d).nom) (disc (Wage.lower c.dw c.y.slip) (v, x))
  polar (age : c.y.slip.age = 0) (d x)
    (h : belt 0.385 x) (l : hood (K.real Grain.p) 0.625 x) (v) :
    Hol (Function.uncurry (c.day d).nom) (disc Wage.basement (v, x))

/-- Fresh metric with improved widths at initialization. -/
structure Fresh : Prop where
  age : c.y.slip.age = 0
  solo : c.pair = false
  fixed (v) : c.y.ledger v = c.y.ledger 0
  blank : (c.y.ledger 0).graze = .blank
  venue (x) : (0.03 ≤ c.y.hall.R x ∨ 1 ≤ |x 3|) →
    c.y.nom 0 x = (shadowCard c.y.print).venue x
  dawn (x) (h : 0.04 ≤ c.y.hall.R x) (v) :
    Hol (Function.uncurry c.y.nom) (disc T.sVal (v, x))
  hood (x) (h : (2:K) ≤ |x 3|) (v) :
    Hol (Function.uncurry c.y.nom) (disc 0 (v, x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon
