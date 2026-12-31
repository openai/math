module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch

/-!
# Era geometry: earlier short chords

ADS `dann`, the chamber before axial elimination. We must handle the earlier
layers L/O/H simultaneously and keep track of their effects on width. A
predicate `Earlier` identifies their geometric regime during this pass.
We also specify pocket probes; see also `G.Wx` for a variety of more stringent
tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Small overhead. -/
abbrev over (y : Slip) : ℝ := y.f / y.page.v 244.85

structure Earlier (b : Ann K) (y : Slip) (t : Skein) : Prop where
  spun : t.Spun
  ann : t.b = b
  dial : t.d = y.nextDial
  buffer : t.buffer = y.nextDialPrices.χ
  room : t.room = y.nextDialPrices.Δ
  pitch : t.pitch = y.nextDialPrices.pi
  cost : t.cost ≤ y.f / (y.page.v 245 : ℝ) ^ 50
  scale : t.scale = b.pocketUnit
  roof : t.roof = false
  zeta : t.ζ = over y
  cut : t.cut = 2 * y.nextDialPrices.δ
  shapes :
    (t.diam = y.nextDial.Ldiam ∧ t.fee = y.nextDialPrices.δ ∧ t.k = 0) ∨
    (t.diam = y.nextDial.Odiam ∧ t.fee = y.nextDialPrices.δ ∧ t.k = 2) ∨
    (t.diam = y.nextDial.Hdiam ∧ t.fee = y.nextDialPrices.W / 2 ∧ t.k = 1)
  side (Y) : t.Center Y → t.ribbon.side Y = 0

/-- Broad pocket widths at depth x in this chamber. -/
def poseWidths (y : Slip) (x : K) : Fin 4 → ℝ :=
  let κ := G.Wx.kappa y x
  ![2 * over y, 2 * over y, κ + over y, κ / 2 + over y]

structure PoseLegit (y : Slip) (X : K → KV 4) : Prop where
  depth : Price y.nextDialPrices.W (X 0 2)
  arc : Arc X
  move : Set.MapsTo X delta (box (poseWidths y (X 0 2)) (X 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
