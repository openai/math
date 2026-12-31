module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Target

/-!
# Cap contact criteria

See ADS rgeo. Entering from another layer, a point can be recognized
as safely inside a cap footprint (`Wet`). At exposed contacts, we
offer tests via pocket coordinates. The corner test involves the two
upper-slot corners which were targeted by the arch; near one of
them a strict displacement to one side lets us know *which* facet
is active (thus which way its tests go). Near zero depth it is
the extreme slots that can be exposed, and tests go toward
decreasing depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false

@[expose] public section
noncomputable section

open Zinc Room ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]
section
variable [Zoom] (h : Hall K)

/-- The two corners, eastern mouth. `true` for the larger z. -/
abbrev targetAt (b : Bool) : K × K := (stone h).tip pen .east b

/-- Cap penetration test (also need level at least .6 times H diameter). -/
def Wet (x : KV 4) : Prop :=
  ∃ a : Site K, (stone h).point a = x ∧ 0 ≤ (stone h).v a ∧
    (((stone h).v a ≤ 0.7 ∧ |(stone h).z pen a| ≤ 1) ∨
     ∃ b, a.gate = .east ∧ |(stone h).z pen a - (targetAt h b).2| ≤ 0.01 ∧
       (stone h).v a ≤ (targetAt h b).1 - h.d ^ s 630)

def vector (a : Site K) (u : KV 4) : KV 4 :=
  difZ ((stone h).chart a.south) a.u u

/-- Site in the cap patch, larger than the footprint. -/
def Patch (x : KV 4) (a : Site K) : Prop :=
  (stone h).point a = x ∧ |(stone h).v a| ≤ 2 ∧ |(stone h).z pen a| ≤ 3

/-- Strictly inward test by meeting layer, up to coordinate errors.
Either decreasing depth fast, or moving along the annulus at low levels. -/
def Inbound (a : Site K) (τ : KV 4) : Prop :=
  ∃ u : KV 4, Cart.size (vector h a u - τ) ≤ h.d ^ s 620 ∧
    Cart.size u ≤ (h.d ^ s 605)⁻¹ ∧
    (u 2 ≤ -(h.d ^ s 609) ∨
     ((stone h).v a ≤ 0.1 ∧ |u 2| ≤ h.d ^ s 620 ∧
      h.d ^ s 605 ≤ |u 3| ∧ (stone h).z pen a * u 3 < 0))

structure Gap (a : Site K) (b : Bool) (r : Reply) : Prop where
  depth :
    let dv := (stone h).v a - (targetAt h b).1
    let dz := |(stone h).z pen a - (targetAt h b).2|
    0.22 * dz - h.d ^ s 630 ≤ dv ∧ dv ≤ 0.28 * dz + h.d ^ s 630
  heading {τ} : τ ∈ r.test →
    ∃ u, vector h a u = τ ∧ h.d ^ s 605 ≤ |u 3| ∧ Cart.size u ≤ 3 * |u 3| ∧
      |u 2| ≤ 2 * (stone h).L * |u 3| ∧
      (h.d ^ s 630 ≤ |(stone h).z pen a - (targetAt h b).2| →
        ((stone h).z pen a - (targetAt h b).2) * u 3 < 0)

structure Response (q : Query) (r : Reply) : Prop where
  low : q.high = false
  location : h.R q.x.2 ∈ Set.Icc 0.004 0.006
  site : ∃ a : Site K, (stone h).point a = q.x.2 ∧
    (stone h).v a ∈ Set.Icc 0 1.1 ∧ |(stone h).z pen a| ≤ 2.1
  corner {a} (b) : Patch h q.x.2 a → a.gate = .east →
    |(stone h).z pen a - (targetAt h b).2| ≤ 0.01 → Gap h a b r
  shallow {a} : Patch h q.x.2 a → (stone h).v a ≤ 0.1 →
    0.7 ≤ |(stone h).z pen a| ∧ ∀ τ ∈ r.test,
      difZ h.level q.x.2 τ ≤ -(h.d ^ s 612) ∧ Cart.size τ ≤ (h.d ^ s 605)⁻¹
  positive {a τ} (d) {α y} : Patch h q.x.2 a → Inbound h a τ →
    α ∈ heights → y ∈ box h q → bite h ≤ r.slope d α y τ

variable [Grain] [Peaks] [PiecerAll] [Iron]

structure Spray (c : Coupon) : Prop where
  wet (d) (x : Pin) : Wet c.y.hall x.2 →
    0.6 * (c.day d).slip.dial.Hdiam ≤ c.y.hall.level x.2 →
    ∃ X : Token, X.role = .rim ∧ X.Valid ∧ (∀ w, 19 ≤ value c X d w x) ∧
      ∀ q, q.x = x → (Iron.get c X).solid q
  response {X q} : X.role = .rim → Due c q X → Response c.y.hall q (reply c X q)

end

variable [Aperture] [Vista] [Bell] [Rider]

class Corner : Prop where
  targeted [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {y : Stagebill} :
    p.OK → y.OK p → ∀ b,
      let tip := targetAt p.hall b
      |tip.1 - 0.96875| ≤ 0.005 ∧
      |tip.2 - (if b then 0.25 else -0.25)| ≤ 0.005 ∧
      Reads tip (target y.b.print.card b)

class Ripple [Grain] [Peaks] [PiecerAll] [Iron] : Prop where
  spray [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Spray e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
