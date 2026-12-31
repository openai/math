module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSoft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# Width allowances for relay pens

In calls on our construction there are many scales, widths,
and chances to lose some widths. Here is a catalog of some
bounds we get to work with in geometry. Cf. `Year`, `Slip.Tailored`,
`Roomy`, `Fees`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom]

def moveFee (y : Slip) : ℝ := y.x * c 180

variable [Desk] [Calendar]

structure Capital (y : Slip) : Prop where
  tailored : y.Tailored
  patterns : y.Patterns Calendar.dw
  leaflet : y.leaflet.Good y.year

  pitch (a) : 10^100 * y.year.charge < y.year.pen a 20000
  stitch (a) : 10^100 * y.year.pen a 20000 < y.year.pen a 45000
  ratio (a) : 10^100 * y.year.pen a 45000 <
    -(y.year.pen a 120000 - 2 * y.year.pen a 400000)
  moveFee_pitch (a) : 10^100 * y.year.pen a 20000 < moveFee y

  η : 10^100 * (Calendar.dw * s 650) < y.year.η
  Δ : 10^100 * (y.year.η * c 60) < y.dialPrices.Δ
  cap : 10^100 * y.dialPrices.Δ < y.year.uCap
  charge : 10^100 * y.year.uCap < y.year.charge
  W : 10^100 * y.dialPrices.Δ < y.dialPrices.W

/-- Can we cover basic expenses? -/
structure Means (y : Slip) (w : ℝ) (k : Crop) (r : Year.Rank) (t : Toll) : Prop where
  charge : 10^100 * (Calendar.dw * s 650 + w + y.fee.finer + y.dialPrices.Δ) < t.charge
  upper : t.charge ≤ y.year.charge
  W : r ≤ 4 → k ≠ .lower → 10^100 * y.dialPrices.W < t.charge
  pole : r = 9 → 10^100 * y.fee.pole ≤ t.charge

  η : 10^100 * (Calendar.dw * s 650) < t.η
  η_bound : t.η ≤ y.year.η
  fee : t.fee = t.η ∨ (6 ≤ r ∧ t.fee = 0)

  cap_fee : t.fee ≤ t.cap
  cap : t.cap ≤ y.year.uCap
  cap_charge : 1000*t.cap ≤ t.charge
  wide : t.wide ≤ t.charge

variable [AlmanacTables] [Bell]

structure Audit (s : Stagebill) : Prop where
  capital : Capital s.b.slip
  means {t k r} : Fees t s.i s.b.slip s.w k r → Means s.b.slip s.w k r t
  margin {t k r} : Roomy t s.i s.b.slip s.w k r →
    10^100 * t.cap < t.charge ∧ (t.cap = 0 ∨ 10^100 * s.b.slip.dialPrices.Δ < t.cap)
  base (k r) : Roomy (Toll.base s.b.slip.year) s.i s.b.slip s.w k r
  zero (k r) : 6 ≤ r → Roomy (Toll.zero s.b.slip.year) s.i s.b.slip s.w k r
  dial : Reads s.b.slip.dial s.b.print.year.dial
  nextDial : Reads s.b.slip.nextDial s.b.print.year.nextDial

structure Move (y z : Brochure) : Prop where
  interlace : y.slip.Interlace z.slip
  Δ : 10^100 * y.slip.dialPrices.Δ < z.slip.dialPrices.Δ
  joint (v x d) : Price 0 d → Price (moveFee y.slip)
    (difZ (Function.uncurry y.nom) (v,x) d - difZ (Function.uncurry z.nom) (v,x) d)
  dif (v x d) : Price 0 d → Price (moveFee y.slip)
    (difZ (y.nom v) x d - difZ (z.nom v) x d)
  price (v x) : Price (moveFee y.slip) (y.nom v x - z.nom v x)
  jet {n} : n ≤ 8 → ∀ v x hs, (∀ j, Price 0 (hs j)) →
    Price (moveFee y.slip) (iterZ n (y.nom v) x hs - iterZ n (z.nom v) x hs)

end

variable [Aperture] [Vista] [Bell] [Rider]

class Cash : Prop where
  audit [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Audit s
  move [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.pair → Move g.y.b g.z.b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
