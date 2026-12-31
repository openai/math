module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gauge

/-!
# The bay of contact with the arch

Most of the arch is on the other side of our gate. For positive
but small clearance, we expect contact with a part of the arch
away from the layers below it: estimates on its own exposure on
that side, good crossings to contact bridge and mates.

There are two sides of this:

* On any take's stage, we can paint the mates, beginning their
  outward direction even before reaching their first encounter
  with the arch (and relying for this on the arch geometry).
* In the full contact accounting tests we can use this to call on
  the arch if facing trouble between a mate and the bridge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart

open Room (Pin)
open Zinc Silo

/-! ## Geometry -/

variable [Request] [Design] [Forecast] [Block]

section

variable [Zoom]

def z (x : KV 4) : K := |lat x|

def y (x : KV 4) : K := crownYK (lat x)

def south (x : KV 4) : Bool := decide (lat x < 0)

def dz (x u : KV 4) : K := difZ z x u

def dR (h : Hall K) (x u : KV 4) : K := difZ h.R x u

variable (b : Brochure)

def gap (x : KV 4) : K := b.hall.R x - dock (rail b) (y x)

structure Front (x : KV 4) : Prop where
  latitude : y x ∈ Icc 0.38 0.93
  gap : 0 ≤ gap b x
  radius : b.hall.R x ∈ Icc 0.021 0.2401

structure Leeward (x : KV 4) : Prop where
  radius : b.hall.R x ∈ Icc 0.021 0.2401
  latitude : y x ≤ 0.93
  gap : 1e-5 ≤ gap b x

/-- Heading briskly north (or south), falling fast. -/
structure Rush (h : Hall K) (x u : KV 4) : Prop where
  north : 0.0001 ≤ dz x u
  size : Cart.size u ≤ 1e4 * dz x u
  slope : dR h x u ∈ Icc (-8 * dz x u) (-0.075 * dz x u)

/-! ## At one year -/

/-- Gauge our excitement about an impending encounter with the arch
by its depth function ("dust"). -/
def dust (e : Bool) (x : Pin) : K :=
  Arch.dustK ⟨shadowCard b.print,b.ledger x.1⟩ e x.2

def dustLevel (x : Pin) : K :=
  dust b (south x.2) x / b.slip.width.deep

structure Signal (x : Pin) : Prop where
  far : 1e-5 ≤ gap b x.2 → dust b (south x.2) x ≤ 0
  near : gap b x.2 ≤ 1e4 * stripe b.hall →
    100 * b.slip.width.deep ≤ dust b (south x.2) x
  advance : dustLevel b x ∈ Icc 23 26 →
    ∀ u, Rush b.hall x.2 u → 0 < difZ (dust b (south x.2)) x (0,u)

def Rising : Prop :=
  ∀ x : Pin, Front b x.2 → 0.89 ≤ y x.2 → Signal b x

end

/-! ## Arch exposure -/

def dustToken (e : Bool) : Zinc.Token := ⟨.arc, if e then 3 else 2⟩

section

variable [Zoom]

/-- Strong rate (strong enough even to contemplate rescue, after comparing retreats). -/
def threshold (h : Hall K) : K := h.d ^ s 625

structure Beat (h : Hall K) (x u : KV 4) : Prop where
  stride : threshold h ≤ |dz x u|
  low : y x ≤ 0.42 → 0 < dz x u
  high : 0.918 ≤ y x → dz x u < 0
  size : Cart.size u ≤ 1000 * |dz x u|
  slope : dR h x u / dz x u ∈ Icc (-0.01) 1

variable [Grain] [Peaks] [PiecerAll] [Iron]
variable (c : Coupon)

/-- Payment from the arch on a due contact in the bay. -/
structure Chord (q : Query) (X : Token) : Prop where
  low : q.high = false
  edge : 0.918 ≤ y q.x.2 →
    X = dustToken (south q.x.2) ∧ (reply c X q).E false q.x = c.y.slip.width.deep
  rush (u) : Rush c.y.hall q.x.2 u → ∀ d α, α ∈ heights →
    threshold c.y.hall ≤ (reply c X q).slope d α q.x u
  corner : Zinc.corner q → ∀ x ∈ box c.y.hall q, ∀ u, Rush c.y.hall x.2 u →
    ∀ d α, α ∈ heights → bite c.y.hall ≤ (reply c X q).slope d α x u
  beat : (y q.x.2 ≤ 0.42 ∨ 0.918 ≤ y q.x.2) →
    ∀ u ∈ (reply c X q).test, Beat c.y.hall q.x.2 u

/-- Accounting support at all these contacts. -/
structure Anchorage : Prop where
  valid (e) : (dustToken e).Valid
  dust (e d x) :
    value c (dustToken e) d false x =
      min 30 (max (-70) (Bay.dust (c.day d) e x / (c.day d).slip.width.deep - 50))
  reach {x : Pin} : Front c.y x.2 → gap c.y x.2 ≤ 1e4 * stripe c.y.hall →
    ∀ d w, ∃ X : Token, X.role = .arc ∧ X.Valid ∧ 19 ≤ value c X d w x
  keep {q} : Anchor c q → 5 ≤ q.rank → Front c.y q.x.2 →
    ¬ gap c.y q.x.2 ≤ 1e4 * stripe c.y.hall
  due {q X} : Due c q X → X.role = .arc →
    ¬ Leeward c.y q.x.2 ∧ (Front c.y q.x.2 → Chord c q X)

end

variable [Aperture] [Vista] [Bell] [Rider]

class Pay : Prop where
  ready [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → Rising a.b

variable [Grain] [Peaks] [PiecerAll] [Iron]

class Arc : Prop where
  ready [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → Anchorage g.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay
