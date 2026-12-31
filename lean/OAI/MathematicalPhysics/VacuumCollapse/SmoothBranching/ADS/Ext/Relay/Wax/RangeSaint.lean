module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeSunray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal

/-!
# Actor's equatorial requests

Additional bridge-actor criteria (`Saint`). These concern depth
certificates for accessing the sweep regions from near the equator
and transversality at the tested covectors. See also `Sunray`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc AxK Room Room.Zones Silo RSky DSL Stave Zinc
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]
variable [PiecerAll] [Iron]

section

variable [Zoom] (c : Coupon)

def bridge (X : Token) : Prop :=
  X.Valid ∧ X.role = .bridge

abbrev sensed (X : Token) (d : Bool) (v : K) (z : KV 4) : K :=
  value c X d false (v,c.point z)

structure Beam (b : Vane) : Prop where
  needed {X v z} : bridge X → b.Needed 53.6 v z →
    sensed c X false v z ≤ 4
  early {X v z} : bridge X → b.Needed 0.01 v z →
    sensed c X false v z ≤ -49.8
  safe {X v z} : bridge X → b.Needed 0 v z →
    sensed c X true v z ≤ -49.8
  awash {v z} : b.Awash v z →
    ∃ X, bridge X ∧ 1.1 < sensed c X false v z ∧ 19 < sensed c X true v z

  collar {X v z} : bridge X → b.Needed 53.6 v z → b.Collar z →
    let x := (v, c.point z)
    let q := Seal.roost.query x
    Seal.roost.charge c x → Due c q X →
    (∀ v' z', b.Collar z' →
      (reply c X q).D true (v',c.point z') = b.q v' z') ∧
      (b.a v z ≤ 56 * b.now.width.wide →
        let m := b.next.width.wide + b.a v z * b.surcharge
        0 ≤ m ∧ m ≤ 100 * (reply c X q).E true x)

structure Sight (a : Take) : Prop where
  band : ∃ k : K, (∃ q, ExactPrice q k) ∧ ∀ v x, a.band v x = k
  flag (e v) : (a.half e v).flag = (a.half e v).haze a.short
  rises {e v l x} :
    (a.half e v).win.pos l = x → Bright ((a.half e v).flag l) →
    Seal.roost.charge c (v,x) →
    ∀ i, ∃ z, (a.half i v).win.pos z = x ∧ Bright ((a.half i v).flag z)
  looks {e v l x} :
    let f := a.half e v
    f.win.pos l = x → Bright (f.flag l) →
    Seal.roost.charge c (v,x) →
    ∀ p, Price 0 p → Coupon.ask x p →
      ExactPrice 0 (p ⬝ᵥ f.guide.heading l) ∧
      ExactPrice 0 (p ⬝ᵥ ((f.guide.g x)⁻¹ *ᵥ f.grad l))

end

variable [Aperture] [Vista] [Bell] [Rider]

def ClearsBelow [AlmanacTables] [Zoom] [Desk] [Calendar]
    (p : Province) (b : Vane) : Prop :=
  ∀ f : Stagebill, f.OK p → ∀ v z, b.Awash v z → ¬b.Top z →
    ∃ X, bridge X ∧ 1.1 < sensed f.coupon X false v z

class Saint : Prop where
  beam [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Upper Calendar.slow → g.pair →
    ∀ τ, g.coupon.tolls τ →
    ∃ b, g.coupon.Points Calendar.slow τ b ∧ Beam g.coupon b ∧ ClearsBelow p b
  sight [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → g.coupon.Upper Calendar.slow → g.pair →
    ∀ d {a : Take}, a.plays → a.b = g.coupon.day d → a.role = .bridge →
      a.crop = .full → Sight g.coupon a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
