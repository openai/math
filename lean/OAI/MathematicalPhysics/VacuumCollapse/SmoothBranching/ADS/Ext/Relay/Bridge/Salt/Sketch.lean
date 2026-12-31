module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.Milestone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.SaltEscort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Suit

/-!
# Portrait of a pair of layers

Here are the sleeve geometry features we'll want to see for the
bridge and its mates. For use at and across the layers, e.g.:

* along an overlap preserve the depth, or hand off to a previous
  layer where clearance is abundant;
* read the motion tests in terms of the label depths, e.g. near
  corners at renewal;
* get exact crossings for exposure in the mate layer;
* win trajectory certificates up from launch through changes of
  metric with limited support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Plate (atTime)

open ZoomCalc
open Set Silo Zinc

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron] [Tube]

section
variable [Zoom]

/-- A good chair for reading the depth. -/
structure Seat (i : Track) (b : Brochure) (e : Bool) (v : K) (q : KV 4) : Prop where
  viable : board.viable i (q 2)
  slab : q ∈ (plate i).slab 0
  g : 60 ≤ gate i b e v q
  top : 38 * topE i b v q ≤ topD i b v q
  bot : 38 * botE i b v q ≤ botD i b v q

/-- Bridge: deep. -/
def Gem (b : Brochure) (e : Bool) (v : K) (q : KV 4) :=
  Seat 0 b e v q ∧ 200 ≤ gate 0 b e v q ∧
    p ^ 7 ≤ topD 0 b v q ∧ p ^ 7 ≤ botD 0 b v q

/-- Point where we can pass to a previous layer: arch, or bridge. -/
def Gone (i : Track) (b : Brochure) (x : Room.Pin) :=
  (Bay.Front b x.2 ∧ Bay.gap b x.2 ≤ 1e4 * stripe b.hall) ∨
    (i ≠ 0 ∧ ∃ e q, pin 0 b e x.1 q = x ∧ Gem b e x.1 q)

def slot (i : Track) (b : Brochure) (v : K) :=
  (Piecer.piece (role i)).sleeveK b.print (b.ledger v) i.val

def val (i : Track) (b : Brochure) (x : Room.Pin) :=
  (slot i b x.1).val false x.2

def score (x y g : K) :=
  min 30 (max (-70) (min (min x y) (g - 30) - 50))

def fare (a : Slip) (dw : ℝ) :=
  10^50 * (a.fee.deep + dw * s 650)

/-- Main chair features. -/
structure Portrait (b : Brochure) (dw : ℝ) : Prop where
  region : Locale b
  amounts (i v q) :
    topE i b v q ∈ Ioc 0 (p ^ 100) ∧ botE i b v q ∈ Ioc 0 (p ^ 100) ∧
      |topD i b v q + q 2 - K.real (board.hi i)| ≤ p ^ 100
  peak_zero : Peaks.peakK 0 ≤ 0.24 + p ^ 31
  peek {e v q} : Gem b e v q →
    let x := (pin 0 b e v q).2
    b.hall.R x ≤ Zinc.peak x - b.hall.d ^ s 260
  formula {i e v q} : Seat i b e v q →
    val i b (pin i b e v q) =
      score (topD i b v q / topE i b v q) (botD i b v q / botE i b v q) (gate i b e v q)
  recover {i x} : -12 ≤ val i b x →
    ∃ e q, Seat i b e x.1 q ∧ pin i b e x.1 q = x
  apron (i v) : (slot i b v).apron = (slot i b v).val false
  wide (i) {x y} : Price (fare b.slip dw) (x - y) →
    High 0 (val i b x - val i b y)
  edge {i e v q} : Seat i b e v q →
    (gate i b e v q ≤ 200 ∨ (i ≠ 0 ∧ botD i b v q ≤ p ^ 10)) →
    Gone i b (pin i b e v q)
  rises {i j e e' v q r} :
    i ≠ 0 → i < j → Seat i b e v q → Seat j b e' v r →
    pin i b e v q = pin j b e' v r →
    200 ≤ gate i b e v q → 200 ≤ gate j b e' v r →
    topD i b v q ≤ p ^ 10 → topD j b v r ≤ p ^ 10 →
    val i b (pin i b e v q) ∈ Icc 0 2 →
    val j b (pin j b e' v r) = val i b (pin i b e v q) →
    ∃ z : K, 0 < z ∧ HasDifZ (fun u => val j b (pin i b e v (atTime q u))) (q 3) 1 z
  ended (v) {x} : ended b.hall x → ∃ e q, pin 0 b e v q = (v, x) ∧ Gem b e v q

/-- Broader recovery, e.g. for certain supports. -/
def post (i : Track) (b : Brochure) (x : Room.Pin) :=
  ∃ e, ∃ q : KV 4, board.viable i (q 2) ∧ q ∈ (plate i).slab 0 ∧
    0 ≤ gate i b e x.1 q ∧ pin i b e x.1 q = x

variable (c : Coupon)

def through (i : Track) (d e : Bool) (v : K) (q : KV 4) :=
  ∃ w, Step c (idx i) w ∧ w.v = v ∧ w.day = d ∧
    w.trace w.length = pin i (c.day d) e v q ∧
    ∀ u ∈ uIcc 0 (q 3), ∃ t ∈ w.span, w.trace t = pin i (c.day d) e v (atTime q u)

abbrev crownTest (Q : Query) := Q.high ∧ Top c.y.hall Q

def Signet (Q : Query) (i : Track) (d e : Bool) (v : K) (q : KV 4) :=
  let r := reply c (idx i) Q
  let b := c.day d
  let x := pin i b e v q
  (r.D d x = topD i b v q ∧ r.E d x = topE i b v q ∧ topD i b v q ≤ p ^ 31) ∨
  (¬ crownTest c Q ∧ i = 0 ∧
    r.D d x = botD i b v q ∧ r.E d x = botE i b v q ∧ botD i b v q ≤ p ^ 31)

abbrev cutRate (i : Track) (Q : Query) (d : Bool) (x : Room.Pin) (u : KV 4) :=
  difZ ((reply c (idx i) Q).D d) x (0, u)

/-- Connection with contact strategy. -/
structure Defense : Prop where
  support {i d x} : ((Iron.get c (idx i)).flag d x ∨ -60 ≤ val i (c.day d) x) →
    post i (c.day d) x
  badge {Q i d e v q} : Due c Q (idx i) → Seat i (c.day d) e v q →
    pin i (c.day d) e v q ∈ nudge c.y.hall Q → Signet c Q i d e v q
  solid {i v x} : Domain c (Jetty.probe v x) → (Iron.get c (idx i)).solid (Jetty.probe v x) →
    ∃ e q, Seat i c.y e v q ∧ pin i c.y e v q = (v, x) ∧
      p ^ 40 ≤ topD i c.y v q ∧ p ^ 40 ≤ botD i c.y v q
  go {i d e v q} : Seat i (c.day d) e v q → q 3 ≠ 0 → through c i d e v q
  run {i w} : Step c (idx i) w → w.swing →
    ∃ e, ∃ q : KV 4, ∃ σ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ w.span,
        let r (u) := atTime q (q 3 + σ * u)
        Seat i (c.day w.day) e w.v (r t) ∧
          w.trace =ᶠ[nhdsZ t] fun u => pin i (c.day w.day) e w.v (r u)
  radial {Q i} : crownTest c Q → Due c Q (idx i) → ∀ d, ∀ x ∈ nudge c.y.hall Q,
    let z := cutRate c i Q d x (c.y.hall.s • Room.Zones.ray x.2)
    z < 0 ∧ ExactPrice 0 z
  glance {Q i j w} : i ≠ j → crownTest c Q → Due c Q (idx i) → Due c Q (idx j) →
    Step c (idx i) w → w.swing →
    ∀ t ∈ w.span, w.trace t ∈ nudge c.y.hall Q →
      let z := cutRate c j Q w.day (w.trace t) (w.velocity t)
      0 < z ∧ Low 0 z

end

variable [Aperture] [Vista] [Bell] [Rider]

class Sketch : Prop where
  first [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → Portrait a.b Calendar.dw
  next [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → Defense g.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt
