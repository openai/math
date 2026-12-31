module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Weave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp

/-!
# Path obligations in the individual layers

For an individual layer, we want:
* the visa criterion to source paths within overlaps;
* trails to waste at dawn for the taper points, using particularly
  safe zones;
* a contribution at renewal to getting out through lanes (including
  situations with corners).

For trails we don't have to supply any marker sets common across
many parameter values. We can just agree on zones at one time,
roles marking points already routed if a `Course` is being set up.
This accommodates having one layer route deep into another.

See ADS `rgeo`, especially paths for splitting the divergence,
reachability for initial mock, and nonpinching of the renewal wastes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Silo Zinc

variable [Request] [Design] [Forecast] [PiecerAll]

/-! ## Paths within overlaps -/

/-- Admissible pencil. -/
def adm (r : Role) (p : Year.Color × Bool) : Prop :=
  p.1 ∈ (Piecer.piece r).colors

def uses (r : Role) (i : ℕ) (p : Year.Color × Bool) : Prop :=
  adm r p ∧ (Piecer.piece r).slot p.1 p.2 = i

variable [Block] [Zoom]

def pen (b : Brochure) (r : Role) (p : Year.Color × Bool) (v : K) : Wing K :=
  (((Piecer.piece r).deckK b.print (b.ledger v) p.1).half .full p.2).wing

/-- Availability of gates and the orbit criterion, with
the apron scores. For durability take the tick echo symmetry. -/
def pass [Loom] (b : Brochure) (r : Role) : Prop :=
  let echo (x y : Node) := ∃ t, AxK.shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t
  let sleeve (v : K) := (Piecer.piece r).sleeveK b.print (b.ledger v)
  (∀ i ∈ (Piecer.piece r).slots,
    Durable echo (b.slip.x * c 100) (fun x => (sleeve x.1 i).apron x.2)) ∧
  ∃ gate : Year.Color × Bool → Node → K,
    (∀ p, adm r p → Durable echo (b.slip.x * c 100) (gate p)) ∧
    ∀ v, Visa b.hall.h (Piecer.piece r).slots (uses r)
      {x | Gulf.Salvage b ((r.rank.val : ℤ) - 1) 10 v x}
      (fun i => (sleeve v i).val false) (fun i => (sleeve v i).apron)
      (fun p x => gate p (v,x)) (fun p => Span (pen b r p v))

/-! ## At dawn -/

variable [Grain] [Peaks]

open AxK

/-- Particularly safe zone. -/
def jewelZone (c : Coupon) (v : K) (X : Token) (x : KV 4) : Prop :=
  0.45 * c.y.slip.dial.Hdiam ≤ c.y.hall.level x ∧
  0.639 * Zinc.p * srad x ≤ cylrad x ∧
  c.y.hall.R x ≤ Peaks.peakK (sdir x 2) - c.y.hall.d ^ s 260 ∧
  ∀ y ∈ disc (c.y.slip.x / c.y.slip.page.v 244.25) x,
    19 ≤ value c X false false (v,y)

def dawnCourse (c : Coupon) (v : K) : Course where
  h := c.y.hall.h
  dock := {x |
    c.y.hall.level x ∈ Set.Icc
      (-0.1 * c.y.slip.dial.Ldiam) (0.65 * c.y.slip.dial.Hdiam) ∧
    c.y.slip.dial.Admit c.y.hall.ann 410 x}
  zone i := {x | ∃ X : Token, X.Valid ∧ X.rank = i ∧ jewelZone c v X x}

/-- Paths for the taper points. In addition, at the wall layer,
paths from the exit strip of a polar valve. -/
structure Sparks (c : Coupon) (v : K) (r : Role) : Prop where
  taper (p) : adm r p → ∀ a,
    let w := pen c.y r p v
    0 < w.chart.light a → 0 < w.shine a.1 → 0 < w.canvas a → w.canvas a ≤ 0.94 →
    w.chart.pos a ∈ (dawnCourse c v).before r.rank.val
  exit : r = .wall → ∀ x, |c.y.hall.R x - 0.116| ≤ 0.222 * ep →
    0.642 * Zinc.p * srad x ≤ cylrad x → cylrad x ≤ 0.664 * Zinc.p * srad x →
    x ∈ (dawnCourse c v).reach r.rank.val

/-! ## Renewal

The valuation fee is `A`. For renewal zones, we want to be
able to include points even near sharp and nearly pinched
boundaries. To check how much room there is, we don't just
ask for high valuation; we can pose queries at nearby anchors,
and ask to be deep enough at every such test. The depth margin
`δ` can be set from the clearance world scale.
-/

variable [Iron]

abbrev probe (v : K) (y : KV 4) : Query :=
  qlow 8 (v,y)

/-- Situation to test. -/
def coat (c : Coupon) (v : K) (X : Token) (y x : KV 4) : Prop :=
  far c.y.hall y ∧ Due c (probe v y) X ∧ Cart.size (x-y) ≤ c.y.hall.d ^ s 650

def thick (c : Coupon) (v A δ : K) (X : Token) (x : KV 4) : Prop :=
  A ≤ value c X false false (v,x) ∧
  ∀ y, coat c v X y x → δ ≤ (reply c X (probe v y)).Z false (50+A) (v,x)

def returnCourse (c : Coupon) (v A δ : K) : Course where
  h := c.y.hall.h
  dock := {x | c.y.hall.level x ≤ 1.1 * c.y.hall.d ^ s 630}
  zone i := {x | ∃ X : Token, X.Valid ∧ X.rank = i ∧ thick c v A δ X x}

/-- Contribution to getting out. -/
structure Colony (c : Coupon) (v A δ : K) (r : Role) : Prop where
  landed {X : Token} {x} : X.role = r → X.Valid → far c.y.hall x →
    Domain c (probe v x) → (Iron.get c X).solid (probe v x) →
    x ∈ (returnCourse c v A δ).reach r.rank.val
  coated {X : Token} {y x} : X.role = r → coat c v X y x →
    δ ≤ (reply c X (probe v y)).Z false (50+A) (v,x) →
    x ∈ (returnCourse c v A δ).reach r.rank.val
  /-- Near the polar trough, even in corners involving the wall,
  we can step radially outwards. -/
  radial : r = .wall → ∀ (X : Token) y, Due c (probe v y) X → X.role = r →
    c.y.hall.R y ∈ Set.Icc (0.116 - 0.33 * ep) (0.116 - 0.31 * ep) →
    u y ≤ 0.30 → ∀ x, Cart.size (x-y) ≤ c.y.hall.d ^ s 650 →
    bite c.y.hall ≤ (reply c X (probe v y)).slope false (50+A) (v,x) (Room.Zones.ray y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
