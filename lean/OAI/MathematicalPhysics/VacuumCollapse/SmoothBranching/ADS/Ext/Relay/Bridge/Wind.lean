module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeSunray

/-!
# Vane template for the bridge

Use an inverse of the unwrapped bridge map as `launch` for `RSky.Vane`.
Here we state one criterion: good forward estimates at the top, together
with the inverse sharp-width test and certain symmetries, give all the
launch requirements (`Points`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Wind

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Stave Stage Silo RSky

variable [Request] [Design] [Forecast] [Block] [Tube]

section

variable [Zoom]

def foot (i : Stick) (b : Brochure) (v : K) (z : KV 4) : KV 4 :=
  Plate.eq.root (bulb i b false v).run z

def vane (i : Stick) (c : Coupon) (μ τ tax : K) : Vane where
  launch v z k := foot i c.z v z k.castSucc
  hub v := (c.z.ledger v).graze
  d := c.y.hall.d
  dw := c.dw
  μ := μ
  τ := τ
  now := c.y.slip
  next := c.z.slip
  surcharge := tax

/-- Uniform collar criterion. -/
structure Bank (i : Stick) (b : Brochure) (v : K) (z : KV 4) : Prop where
  slab : foot i b v z ∈ Plate.eq.slab 0
  run : (bulb i b false v).run (foot i b v z) = z
  porch : Lantern.porch b (foot i b v z)
  lit : Plate.eq.lit 1 z
  start : |foot i b v z 2 - 0.24| ≤ 0.001
  aff : |foot i b v z 3| ≤ 0.001

def Breezy (b : Vane) : Prop :=
  ∀ (v : K → K) (z : K → KV 4), Arc v → Arc z →
    (∀ t ∈ delta, b.Collar (z t) ∧
      b.Moves b.hubFee b.spatialFee (v 0) (v t) (z 0) (z t)) →
    Arc (fun t => b.launch (v t) (z t)) ∧
      ∀ t ∈ delta, b.Wisp (b.launch (v 0) (z 0)) (b.launch (v t) (z t))

structure Spinning (i : Stick) (c : Coupon) (μ τ tax : K) : Prop where
  bank (v z) : (vane i c μ τ tax).Collar z → Bank i c.z v z
  wage : Breezy (vane i c μ τ tax)
  periods {j k : K} : IntK j → IntK k → ∀ v, ∀ q ∈ Plate.eq.slab 0,
    (bulb i c.z false v).run (shift (j*τ) (k*(2*K.pi)) q) =
      shift (j*τ) (k*(2*K.pi)) ((bulb i c.z false v).run q)
  pos : 0 < tax
  exact_price : ExactPrice ((s 260 : ℝ) / s 800 * c.y.slip.fee.wide) tax

end

variable [Grain] [Aperture] [Vista] [Bell] [Rider]

class Sextant : Prop where
  points [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {i : Stick}
      {g : Ensemble} {τ tax : K} :
    p.OK → i.plate = .eq →
    g.OK p → g.coupon.Upper Calendar.slow → g.pair →
    Lantern.Tests p i →
    Spinning i g.coupon Calendar.slow τ tax →
    g.coupon.Points Calendar.slow τ (vane i g.coupon Calendar.slow τ tax)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Wind
