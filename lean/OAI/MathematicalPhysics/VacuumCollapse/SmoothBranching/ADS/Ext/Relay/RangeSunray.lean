module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangePalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Top
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp

/-!
# Equatorial access

Interface near the equator (`Sunray`, `SunGlass`). Routing
and posing consistent with both sweep regions and Vane, and
regularity for the frequency cutoffs on suitable probes.

Covector tests use the ordinary transpose of the polar Jacobian
at a nearby point; here momenta and positions passed to `ask`
are in Cartesian coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc AxK Room Room.Zones Silo RSky
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Grain] [Press] [Loom] [Facia]

namespace Coupon

variable [Zoom] (c : Coupon) (μ : K)

/-- Convert from polar coordinates scaled about the throat
to cartesian position. -/
def point (z : KV 4) : KV 4 :=
  polar (Function.update z 2 (3 + c.y.hall.s * z 2))

/-- The candidate time period. -/
def tolls (τ : K) : Prop :=
  ∀ j, IntK j → ∀ v, Wallet.Tick c.z v v (j*τ)

/-- Equatorial collar routing data for the last day of the pair. -/
structure Points (τ : K) (b : Vane) : Prop where
  hub (v) : b.hub v = (c.z.ledger v).graze
  d : b.d = c.y.hall.d
  dw : b.dw = c.dw
  mu : b.μ = μ
  period : b.τ = τ
  now : b.now = c.y.slip
  next : b.next = c.z.slip
  quality : b.Quality
  rule : b.Rule c.y.hall.s (fun v => Harbor.chart polar (c.z.nom v))

/-- Linking collar depth tests to the sweep regions. -/
structure Leads (b : Vane) : Prop where
  awash {v z} : b.Awash v z →
    0.96 < (c.y.atlas v).through 9 (c.point z) ∧
      19 < (c.z.atlas v).through 9 (c.point z)

  needed {v z} : b.Needed 53.6 v z →
    (v,c.point z) ∈ (c.face μ .upper).pocket 4 ∩ (c.face μ .upper).cold 4 0.2
  early {v z} : b.Needed 0.01 v z →
    (v,c.point z) ∈ ((c.single false).face μ .wide).cold 4 0.2
  safe {v z} : b.Needed 0 v z →
    (v,c.point z) ∈ (c.face μ .wide).cold 4 0.2
  probes : ∀ a ∈ b.probes,
    (fun t => ((a t).1, c.point (a t).2)) ∈ (c.face μ .wide).probes 4 ∧
    ∀ t ∈ delta, ((a t).1,c.point (a t).2) ∈ (c.face μ .wide).roost

/-- A direction test for a covector p near a pin position. -/
def ask (x p : KV 4) : Prop :=
  ∃ q ∈ polarDom, ∃ p' : KV 4,
    High 0 (x - polar q) ∧ High 0 (p - p') ∧
      let k := (polarJac q)ᵀ *ᵥ p'
      |k 0 + 1 / K.sqrt 27| ≤ 0.001 ∧
        |k 1 + 0.24| ≤ 0.001 ∧ |k 2| ≤ 0.001 ∧
        |(|k 3|) - K.sqrt (1 - 0.24^2)| ≤ 0.001

/-- The direction test suffices for using the frequency cutoffs
on collar probes. -/
def Goes : Prop :=
  ∀ a ∈ (c.face μ .wide).probes 4,
    (∀ t ∈ delta, a t ∈ (c.face μ .wide).roost) →
    ∀ p, Arc p →
      (∀ t ∈ delta, ExactPrice 0 (p t) ∧ ask (a t).2 (p t)) →
      ∀ d, ∀ i ∈ Press.cells .full, (i.rank = 6 ∨ i.rank = 8) →
        let j := c.day d
        ∀ᶠ h : KV 4 × KV 4 in nhdsZ 0,
          Pen.Glass.Probe 0 (j.slip.leaflet.tau i) (fun t => j.nom (a t).1)
            (fun t => Press.staveK j.print (j.ledger (a t).1) .full i)
            (fun t => Press.bandK j.print (j.ledger (a t).1) .full i)
            (fun t => (a t).2 + h.1) (fun t => p t + h.2)

end Coupon

variable [Aperture] [Vista] [Bell] [Rider]

/-- Awash clearance for a second printing at the first day. -/
def Coupon.Reroutes [AlmanacTables] [Zoom] [Desk] [Calendar]
    (c : Coupon) (p : Province) (b : Vane) : Prop :=
  ∀ f : Stagebill, f.OK p →
  (∀ v, Wallet.zone f.b v .upper 0.96 ⊆ Wallet.zone c.y v .upper 0.96) →
  ∀ v z, b.Awash v z → 0.96 < (f.b.atlas v).through 9 (c.point z)

class Sunray : Prop where
  leads [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Upper Calendar.slow → g.pair →
    ∀ τ, g.coupon.tolls τ →
    ∃ b, g.coupon.Points Calendar.slow τ b ∧ g.coupon.Leads Calendar.slow b ∧
      g.coupon.Reroutes p b

class SunGlass : Prop where
  goes [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Upper Calendar.slow → g.pair →
    g.coupon.Goes Calendar.slow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
