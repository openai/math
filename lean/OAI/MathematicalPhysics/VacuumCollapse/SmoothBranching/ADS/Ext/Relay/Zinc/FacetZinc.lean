module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetEaves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Sleeve contacts

Here we set up tests on the sleeve valuations, inside an era.
These help verify acquisition and zone movement in the aggregate.
Recall that high means acquired. Contact values of interest range
roughly from `-18` to `18`; a well-acquired core buys `19`. We
verify the local tests around anchors: points not excused as buried in a core.

We are interested in movement along the ruling *outward* from an
anchor of integration (switch of a primitive). `Walk` is in this
orientation, even if used to reason backwards from its endpoint.
A major goal is that acquisition up to a layer is preserved along
walks, including walks of later layers or even the next year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc
open Room (Pin)
open Room.Zones (capped ray)
open Silo (Brochure)

variable [Request] [Design] [Forecast]

section
variable [Block] [Zoom] [Grain] [Peaks] [PiecerAll]

/-! ## Posing a question -/

/-- Lateral scale. -/
abbrev p : K := K.real Grain.p

/-- Polar radial scale. -/
abbrev ep : K := K.real Grain.ep

/-- Inclination coordinate in units of the lateral scale. -/
def u (x : KV 4) : K :=
  K.sqrt (1 - (ray x 3)^2) / p

variable (h : Hall K)

/-- Clearance scale in the upper zone. -/
def gamma : K := h.d ^ s 272

def far (x : KV 4) : Prop :=
  h.d ^ s 630 ≤ h.level x

/-- The test on the upper side. -/
def crown (x : KV 4) : Prop :=
  cut x - 2 * gamma h ≤ h.R x

/-- Polar posture; used with ranks `8` and `9`. -/
def polar (x : KV 4) : Prop :=
  |Hall.radius x - 3| ≤ 0.45 ∧ u x ≤ 0.68

/-- For radial comparison on the lower side near the pole layer. -/
def trough (x : KV 4) : Prop :=
  h.R x ∈ Set.Icc (0.116 - 0.61 * ep) (0.116 - 0.32 * ep) ∧ u x ≤ 0.39

variable (c : Coupon)

/-- A query. `high` asks for more in the reply (and has restricted
domain). `wide` is for asking about the wide upper zone. -/
structure Query where
  high : Bool
  rank : ℤ
  wide : Bool
  base : Bool
  x : Pin

/-- A query on top, where each sleeve is to be sorted into
an upper panel. -/
def Top (q : Query) : Prop :=
  q.rank = 9 ∧ crown h q.x.2

/-- Where we do a contact test. -/
structure Domain (q : Query) : Prop where
  rank : q.rank ∈ Set.Icc 3 9
  far : far c.y.hall q.x.2 ∨ q.rank = 3 ∧ q.base = false ∧
    0.865 * c.y.slip.dial.Hdiam ≤ c.y.hall.level q.x.2
  high : q.high → Top c.y.hall q ∨ (8 ≤ q.rank ∧ polar q.x.2)
  wide : q.wide → q.high ∧ Top c.y.hall q

/-- Nudge on which to supply a depth and its estimates. We can
use no nudge down at the mouth, as in the additional rank-three
tests. -/
def nudge (q : Query) : Set Pin :=
  {y | y = q.x ∨
    (far h q.x.2 ∧ Cart.size (y.2 - q.x.2) ≤ h.d ^ s 650) ∨
    (q.high ∧
      Cart.size (Hall.spatialPart (y.2 - q.x.2)) ≤ h.d ^ s 255 ∧
      |h.R y.2 - h.R q.x.2| ≤ h.d ^ s 255)}

/-- For the quantitative corner test. -/
def box (q : Query) : Set Pin :=
  {y | y.1 = q.x.1 ∧ Cart.size (y.2 - q.x.2) ≤ h.d ^ s 650}

def sleeve (X : Token) (d : Bool) (v : K) : Sleeve K :=
  slotK (c.day d).print ((c.day d).ledger v) X

/-- Valuation seen by the test (`w=true` for wide). -/
def value (X : Token) (d w : Bool) (x : Pin) : K :=
  (sleeve c X d x.1).val w x.2

/-- Observability by valuation or glimpse or particular aperture flag.
We can check these at any point of the nudge. -/
def Scan (X : Token) (flag : Bool → Pin → Prop) (q : Query) : Prop :=
  ∃ y ∈ nudge c.y.hall q, ∃ d,
    (∃ w, (w = true → q.high ∧ Top c.y.hall q) ∧ -69 ≤ value c X d w y) ∨
    (q.high ∧ ∃ pan, 0.3 ≤ ((sleeve c X d y.1).panel pan).eye y.2) ∨
    flag d y

/-! ## Replies -/

/-- Local data from a sleeve: depth, retreat, test velocities,
and classification by panel (need not be some panel in general). -/
structure Reply where
  D : Bool → Pin → K
  E : Bool → Pin → K
  test : Set (KV 4)
  tag : Option Panel

/-- A depth inequality cutoff: we work with `D - α * E`. `α = 50`
is the zero of the score in a sleeve. We also need values from
`α = -20` (very low) up to about `α = 70`. Include some slack.
-/
def heights : Set K := Set.Icc (-25) 90

namespace Reply

variable (r : Reply) (d : Bool)

/-- Wide replacement of the retreat width in scoring. -/
def cost (w : Bool) : Pin → K :=
  if w && r.tag == some .upper then fun _ => gamma h else r.E d

/-- Depth difference for an aperture inequality. -/
def Z (α : K) (x : Pin) : K :=
  r.D d x - α * r.E d x

def slope (α : K) (x : Pin) (τ : KV 4) : K :=
  difZ (r.Z d α) x (0,τ)

end Reply

/-- Basic local price of giving a reply. -/
structure Current (X : Token) (q : Query) (r : Reply) : Prop where
  pos (d) {y} : y ∈ nudge c.y.hall q → 0 < r.E d y
  /-- At every point in the nudge these are genuine depth functions. -/
  value (d w) {y} : (w = true → q.high ∧ Top c.y.hall q) → y ∈ nudge c.y.hall q →
    value c X d w =ᶠ[nhdsZ y] fun x =>
      min 30 (max (-70) (r.D d x / r.cost c.y.hall d w x - 50))
  depth_lift (d) : LiftsOn (r.D d) (nudge c.y.hall q)
  retreat_lift (d) : LiftsOn (r.E d) (nudge c.y.hall q)
  depth (d) {y} : y ∈ nudge c.y.hall q → HolAt (r.D d) y
  retreat (d) {y} : y ∈ nudge c.y.hall q → HolAt (r.E d) y
  /-- Advance. -/
  shrink {y} : c.pair → y ∈ nudge c.y.hall q → High 0 (r.E true y / r.E false y)
  drift {y} : c.pair → y ∈ nudge c.y.hall q →
    High 0 ((r.D true y - r.D false y) / r.E false y)
  solo : c.pair = false → r.D true = r.D false ∧ r.E true = r.E false

/-- Very small positive bound for strict corners. -/
def bite : K := h.d ^ s 655

/-- We ask for quantitative control for the renewal corner test,
which only uses short replies and walks through the wall layer.
A test vector that is strictly inward for the slot is also strictly
inward for *all* other slots under consideration by `Cross` below.
-/
def corner (q : Query) : Prop :=
  q.rank = 8 ∧ q.high = false

structure CurrentCorner (q : Query) (r : Reply) : Prop where
  lip (d) {α y τ} : α ∈ heights → y ∈ box h q → Cart.size τ ≤ 1 →
    |r.slope d α y τ| ≤ (bite h)⁻¹
  trial : ∃ τ ∈ r.test, Cart.size τ ≤ 1 ∧
    ∀ d, ∀ α ∈ heights, ∀ y ∈ box h q, bite h ≤ r.slope d α y τ

/-- Panel recognized on top. -/
def topPanel : Role → Option Panel
  | .bridge | .wall => some .wide
  | .mate | .pole => some .upper
  | _ => none

/-- Panel recognized off top in high queries (polar). -/
def lowerPanel : Role → Option Panel
  | .pole => some .lower
  | _ => none

/-- Classification for larger queries. In particular, on top only
bridge and higher slots can scan; in the polar query only wall/pole. -/
structure CurrentHigh (X : Token) (q : Query) (r : Reply) : Prop where
  top : Top h q → (topPanel X.role).isSome ∧ r.tag = topPanel X.role
  polar_only : polar q.x.2 → X.role = .wall ∨ X.role = .pole
  lower : ¬ Top h q → r.tag = lowerPanel X.role
  width (d) {y} : y ∈ nudge h q → r.E d y ≤ gamma h / 1000
  /-- On top the slope is negative, so one can move outwards
  (larger radius) without entering any footprint. -/
  falling (d) {α} : Top h q → α ∈ heights →
    let z := r.slope d α q.x (h.s • ray q.x.2)
    z < 0 ∧ Low 0 z
  /-- On the trough we similarly get positive slope. -/
  rising (d) {α} : q.rank = 9 → ¬Top h q → trough h q.x.2 → α ∈ heights →
    let z := r.slope d α q.x (h.s • ray q.x.2)
    0 < z ∧ Low 0 z
  /-- A pole slot on top must be close to the polar cap. -/
  polar_pole : X.role = .pole → u q.x.2 ≤ 0.35

/-- Two replies at a query, for different tokens. -/
structure Cross (q : Query) (X Y : Token) (r t : Reply) : Prop where
  /-- Every test velocity points strictly into the other exposure.
  There's one exception for pole near wall (grazing). -/
  strict (d) {α τ} : (X.role = .pole → Y.role ≠ .wall) → τ ∈ r.test → α ∈ heights →
    0 < t.slope d α q.x τ
  high (d) {α τ} : q.high → (X.role = .pole → Y.role ≠ .wall) →
    τ ∈ r.test → α ∈ heights → Low 0 (t.slope d α q.x τ)
  corner (d) {α y τ} : corner q → τ ∈ r.test → α ∈ heights → y ∈ box h q →
    bite h ≤ t.slope d α y τ
  /-- Two slots can't both represent the same sweep panel. -/
  distinct {pan} : q.high → r.tag = some pan → t.tag ≠ some pan

/-! ## Walks

A walk is access to a whole trajectory segment in a particular
slot, on which we may want to move. We want to test the contacts
with other sleeves along the walk.

Two flavors:

* `swing`: a movement on actual pencils. Includes what we need to
  test acquisition.
* Otherwise: a movement in a chart. We may use a wider sleeve, for
  example when checking sameness of two scores despite a change of
  nomination. This flavor need only support certain movements.
-/

structure Walk where
  run : K → KV 4
  length : K
  day : Bool
  v : K
  swing : Bool

def Walk.span (w : Walk) : Set K := Set.Icc 0 w.length
def Walk.trace (w : Walk) (t : K) : Pin := (w.v, w.run t)
def Walk.velocity (w : Walk) (t : K) : KV 4 := difZ w.run t 1

/-- A slot's strategy for contacts.

* `solid` means deep inside; can excuse tests even when it's a
  *different* slot that's solid.
* `flag` for where the pencil is used.
* `reply` to the local query, meaningful when scanned at an anchor.
* `onFoot` for when a walk is supported.
-/
structure Plan where
  solid : Query → Prop
  flag : Bool → Pin → Prop
  reply : Query → Reply
  onFoot : Walk → Prop

end

/-- Strategies. -/
class Iron where
  get [Zoom] : Coupon → Token → Plan

section
variable [Block] [Zoom] [Grain] [Peaks] [PiecerAll] [Iron]
variable (h : Hall K) (c : Coupon)

structure Anchor (q : Query) : Prop extends Domain c q where
  void {X} : X.Valid → X.rank ≤ q.rank → ¬ (Iron.get c X).solid q

/-- Situation in which a reply is required. -/
structure Due (q : Query) (X : Token) : Prop where
  valid : X.Valid
  rank : X.rank ≤ q.rank
  anchor : Anchor c q
  scan : Scan c X (Iron.get c X).flag q

def reply (X : Token) : Query → Reply := (Iron.get c X).reply

/-- A supported walk; in movement arguments we won't need
zero-length walks. -/
structure Step (X : Token) (w : Walk) : Prop where
  valid : X.Valid
  length : 0 < w.length
  onFoot : (Iron.get c X).onFoot w

/-- Putting the query on a walk for an own-slot test. -/
structure On (X : Token) (w : Walk) (q : Query) (t : K) : Prop where
  anchor : Anchor c q
  rank : X.rank ≤ q.rank
  base : q.base = false
  swing : w.swing ∨ q.rank = 9
  wide : q.wide → w.swing ∧ (X.role = .bridge ∨ X.role = .wall)
  pos : q.x = w.trace t
  time : t ∈ w.span

/-- Regularity and own-slot obligations for the walk. -/
structure Walks (X : Token) (w : Walk) : Prop where
  regular : LiftsOn w.run w.span
  hol {t} : t ∈ w.span → HolAt w.run t
  /-- Actual sways activate the flag. -/
  flag {t} : w.swing → t ∈ w.span → (Iron.get c X).flag w.day (w.trace t)
  scan {q t} : On c X w q t → Scan c X (Iron.get c X).flag q
  tangent {q t} : On c X w q t →
    ∃ a : K, 0 < a ∧ (q.high → a = 1) ∧ a • w.velocity t ∈ (reply c X q).test
  /-- The own valuation is effectively fixed along the walk.
  Even on newer pencils: their depth differs little on this scale.
  Only a claim at anchors. -/
  wafer : ∃ val, ∀ ⦃q t⦄, On c X w q t →
    High 0 (value c X false false q.x - val)

/-! ## When moving a later slot through an earlier exposure

We also need acquisition up to rank `k` to survive when moving on
*later* slots. At such a contact there will be a query at the rank,
but the moving slot doesn't owe a reply. Nevertheless we have the
key strict inward derivative in most cases.

* At the pole we again exempt a grazing pair (pole moving through
  the wall exposure).
* For another case (mate moving through bridge) we can allow a loss
  if the walk in fact briskly enters the acquisition of a third
  sleeve (here arch).
-/

/-- Short query for movements. -/
def qlow (j : ℤ) (x : Pin) : Query := ⟨false, j, false, false, x⟩

section
variable (w : Walk) (j : ℤ) (t : K)

def along (Y : Token) : K :=
  value c Y false false (w.trace t)

/-- Depth difference slope in units of retreat. -/
def alongRate (Y : Token) (α : K) : K :=
  let r := reply c Y (qlow j (w.trace t))
  r.slope false α (w.trace t) (w.velocity t) / r.E false (w.trace t)

/-- Entry into acquisition makes an adverse derivative harmless. -/
def Rescue (Y : Token) : Prop :=
  ∃ (Z : Token) (fast slow : K),
    Z.Valid ∧ Z.rank ≤ j ∧ -56 ≤ along c w t Z ∧
    0 < fast ∧ 0 ≤ slow ∧ High 0 (slow / fast) ∧
    ∀ s ∈ Set.Icc t w.length, Anchor c (qlow j (w.trace s)) →
      (along c w s Z ∈ Set.Icc (-57) 18 →
        ∀ α ∈ heights, fast ≤ alongRate c w j s Z α) ∧
      (along c w s Y ∈ Set.Icc (-19) 18 →
        ∀ α ∈ heights, -slow ≤ alongRate c w j s Y α)

end

/-- Testing the earlier exposure `Y` along a later walk. -/
def Ahead (X Y : Token) : Prop :=
  (X.role = .pole → Y.role ≠ .wall) →
  ∀ ⦃w⦄, Step c X w → w.swing →
  ∀ ⦃j⦄, j < X.rank → ∀ t ∈ w.span,
    Due c (qlow j (w.trace t)) Y → along c w t Y ∈ Set.Icc (-18) 18 →
      (∀ α ∈ heights, 0 < alongRate c w j t Y α) ∨ Rescue c w j t Y

/-- Test for pole against wall. It covers movement testing either of
the last two ranks. Assume contact and then exposure throughout a
subsegment. If wall valuation cannot increase then it cannot decrease
either (in halo sense; and the slot in question may change). -/
def Concession (X Y : Token) : Prop :=
  X.role = .pole → Y.role = .wall →
  ∀ ⦃w⦄, Step c X w →
  ∀ ⦃j⦄, (w.swing ∨ j = 9) →
  ∀ t ∈ w.span, Due c (qlow j (w.trace t)) Y →
    along c w t Y ∈ Set.Icc (-18) 18 →
    ∀ u ∈ Set.Icc t w.length,
      (∀ a ∈ Set.Icc t u,
        Anchor c (qlow j (w.trace a)) ∧
        ∀ Z : Token, Z.Valid → Z.rank ≤ j → along c w a Z ≤ along c w t Y ∧
          (t < a → along c w a Z < along c w t Y)) →
      ∃ Z : Token, Z.Valid ∧ Z.rank ≤ j ∧
        capped (along c w t Y - along c w u Z) 0

/-- Local invoice for a slot, for contact analysis. -/
structure Earns (X : Token) : Prop where
  value_lifts (d w) : Lifts (value c X d w)
  value_mem (d w x) : value c X d w x ∈ Set.Icc (-70) 30
  solid {q} : Domain c q → X.rank ≤ q.rank → (Iron.get c X).solid q →
    19 ≤ value c X q.base q.wide q.x
  current {q} : Due c q X → Current c X q (reply c X q)
  corner {q} : Due c q X → corner q → CurrentCorner c.y.hall q (reply c X q)
  high {q} : Due c q X → q.high → CurrentHigh c.y.hall X q (reply c X q)
  /-- Depth at the flag. -/
  flag {q d y} : Due c q X → y ∈ nudge c.y.hall q → (Iron.get c X).flag d y →
    42 * (reply c X q).E d y ≤ (reply c X q).D d y
  walk {w} : Step c X w → Walks c X w

/-- Local invoice for pairs, both orders to be tested. -/
structure PairTest (X Y : Token) : Prop where
  cross {q} : Due c q X → Due c q Y →
    Cross c.y.hall q X Y (reply c X q) (reply c Y q)
  ahead : Ahead c X Y
  concession : Concession c X Y

structure Earned : Prop where
  slot {X : Token} : X.Valid → Earns c X
  pair {X Y : Token} : X.Valid → Y.Valid → X ≠ Y → PairTest c X Y

/-! ## Guards

Several solid regions and support restrictions.
-/

/-- Current peak (upper reference). -/
def peak (x : KV 4) : K := Peaks.peakK (lat x)

/-- Roof band — includes a neighborhood of the separator. -/
def roof (x : KV 4) : Prop :=
  cut x - 2 * p^30 ≤ h.R x ∧ h.R x ≤ peak x - h.d ^ s 271.7

/-- Job of a slot for support. -/
structure Settled (X : Token) (x : KV 4) : Prop where
  annulus : h.R x ∈ Set.Icc 0.001 0.8
  off : h.off x ≤ - 0.5
  top : X.role ≠ .pole → h.R x < peak x + h.d ^ s 271.7
  bridge : X.role ≠ .bridge → h.R x < 0.239

def Located (X : Token) : Prop :=
  ∀ d w x, (-60 ≤ value c X d w x ∨ (Iron.get c X).flag d x) → Settled c.y.hall X x.2

/-- Core up to the wall on most of the roof;
on a polar part allow the pole sleeve too. -/
def OnRoof (x : Pin) : Prop :=
  ∀ d w, ∃ X : Token, X.Valid ∧ 19 ≤ value c X d w x ∧ (0.30 ≤ u x.2 → X.rank ≤ 8)

/-- Core near the edge of `far`. -/
def Belt : Prop :=
  ∀ d w x, c.y.hall.level x.2 ∈
      Set.Icc (0.97 * c.y.hall.d ^ s 630) (2 * c.y.hall.d ^ s 630) →
    ∃ X : Token, X.Valid ∧ 19 ≤ value c X d w x ∧ X.rank ≤ 4

structure Guards : Prop where
  located {X : Token} : X.Valid → Located c X
  roof {x} : roof c.y.hall x.2 → OnRoof c x
  belt : Belt c

/-! ## Movement claims

We summarize some derived geometry in atlas terms for consumers.

* A low-level set is where the through score is low.
* For a sweep panel we have another low score (zone). It uses
  through the pole rank; for one panel there is a nonstandard
  through formula.
-/

variable [Loom]

/-- Atlas at a spectator. -/
abbrev page (b : Brochure) (v : K) : Atlas K :=
  Loom.atlasK b.print (b.ledger v)

/-- Through formula from sleeve values. -/
def cost (j : ℤ) (d w : Bool) (x : Pin) : K :=
  through (fun X => sleeve c X d x.1) w j x.2

/-- Where through is low (and far). -/
def low (b : Brochure) (j : ℤ) (a : ℝ) : Set Pin :=
  {x | far b.hall x.2 ∧ capped ((page b x.1).through j x.2) a}

/-- Zone from atlas. -/
def zone (b : Brochure) (P : Panel) (a : ℝ) : Set Pin :=
  {x | capped (P.read (page b x.1) x.2) a}

/-- On the appropriate side (separation from equality will follow). -/
def side (P : Panel) (x : KV 4) : Prop :=
  if P = .lower then h.R x ≤ cut x else cut x ≤ h.R x

/-- Margin in a zone. -/
def sideClear (P : Panel) (x : KV 4) : Prop :=
  if P = .lower then h.R x < cut x - 2 * p^30 else peak x - h.d ^ s 271.7 < h.R x

def Walk.keeps (w : Walk) (U : Set Pin) : Prop :=
  ∀ t ∈ w.span, ∀ s ∈ Set.Icc t w.length, w.trace s ∈ U → w.trace t ∈ U

/-- Safe levels. -/
def fees : Set ℝ := Set.Icc (-17.6) 17.6

structure Gold : Prop where
  through (j d x) : (page (c.day d) x.1).through j x.2 = cost c j d false x
  anchor {q} : Domain c q → capped (cost c q.rank q.base q.wide q.x) 17.6 → Anchor c q
  zone {a} (d P x) : a ∈ fees →
    (x ∈ Zinc.zone (c.day d) P a ↔ far c.y.hall x.2 ∧ side c.y.hall P x.2 ∧
      capped (cost c 9 d (P == .wide) x) a)
  clear {a d P x} : a ∈ fees → x ∈ Zinc.zone (c.day d) P a → sideClear c.y.hall P x.2
  nest {a} (d) : a ∈ fees → Zinc.zone (c.day d) .upper a ⊆ Zinc.zone (c.day d) .wide a
  advance {a j} : c.pair → a ∈ fees → ((3:ℤ) ≤ j) →
    low c.z j a ⊆ low c.y j (-17.6)
  advance_zone {a} (P) : c.pair → a ∈ fees →
    Zinc.zone c.z P a ⊆ Zinc.zone c.y P (if P = .wide then a else -17.6)
  movement {a X w j} : Step c X w → w.swing → a ∈ fees → (4:ℤ) ≤ j →
    w.keeps (low c.y j a)
  movement_zone {a X w P} : Step c X w → a ∈ fees →
    (P = .wide → w.swing ∧ (X.role = .bridge ∨ X.role = .wall)) →
    w.keeps (Zinc.zone c.y P a)
  /-- A little farther into the low levels for rank 3. -/
  rim {a X w} : Step c X w → w.swing → a ∈ fees → ∀ t ∈ w.span, ∀ u ∈ Set.Icc t w.length,
    (∀ s ∈ Set.Icc t u, 0.865 * c.y.slip.dial.Hdiam ≤ c.y.hall.level (w.run s)) →
      capped ((page c.y w.v).through 3 (w.run u)) a →
      capped ((page c.y w.v).through 3 (w.run t)) a
  /-- No current flag where very low. -/
  dark {d X x j} : X.Valid → X.rank ≤ j →
    x ∈ low (c.day d) j (-8.1) → ¬ (Iron.get c X).flag d x
  dark_wide {d X x} : X.Valid → X.role ≠ .mate → X.role ≠ .pole →
    x ∈ Zinc.zone (c.day d) .wide (-8.1) → ¬ (Iron.get c X).flag d x

/-! ## Connecting walks to pencils

Here we ask that the support flags are large enough, and walks
include the right movement along each pencil. Also that sleeves can
process their end tapers.
-/

open DSL (Coord Launch)

/-- March along a ruling, from `s` towards `t`, at unit speed
in affine parameter. -/
def marching (day : Bool) (v : K) (g : Coord K → KV 4) (l : Launch K)
    (s t : K) : Walk where
  run u := g (l, if s < t then s+u else s-u)
  length := |t-s|
  day := day
  v := v
  swing := true

/-- What we ask for the pencil in a half (from the indicated
sleeve slot). We use the guards before warping. -/
structure Hop (X : Token) (d : Bool) (v : K) (f : Half K) : Prop where
  valid : X.Valid
  flag {a} : 0 < f.light a ∨ 0 < f.flag a ∨ (∃ b, 0 < f.haze b a) →
    (Iron.get c X).flag d (v, f.win.pos a)
  walk {l s t} : 0 < f.light (l,s) → 0 < f.light (l,t) →
    ((s < t ∧ 0 < f.minus (l,s)) ∨ (t < s ∧ 0 < f.plus (l,s))) →
    (Iron.get c X).onFoot (marching d v f.win.pos l s t)
  /-- The far end tapers are buried at an earlier rank of the
  first day. -/
  snag {a} : 0 < f.light a → 0 < f.shine a.1 →
    0 < f.canvas a → f.canvas a ≤ 0.94 → far c.y.hall (f.win.pos a) →
    ∀ w, ∃ Y : Token, Y.Valid ∧ Y.rank < X.rank ∧
      19 ≤ value c Y false w (v, f.win.pos a)

/-- The slot for a particular wing. -/
def token (r : Role) (color : Year.Color) (e : Bool) : Token :=
  ⟨r, (Piecer.piece r).slot color e⟩

/-- Obligation for a role. -/
def Hops (r : Role) : Prop :=
  ∀ color ∈ (Piecer.piece r).colors, ∀ d v crop e,
    Hop c (token r color e) d v
      (((Piecer.piece r).deckK (c.day d).print ((c.day d).ledger v) color).half crop e)

/-- Coupon geometry in working order. -/
structure Rich : Prop extends Earned c, Guards c where
  hops (r) : Hops c r

/-! ## Sharing the obligations -/

/-- Whose layer checks coverage on the roof here? -/
def owner (x : KV 4) : Role :=
  if u x < 0.30 ∧ h.R x ≤ 0.116 + 0.46 * ep then .pole
  else if Peaks.wall.k |lat x| < Peaks.mid.k |lat x| ∧ peak x = Peaks.mid.k |lat x| then .bridge
  else .wall

structure Funded (r : Role) : Prop where
  slot {X : Token} : X.role = r → X.Valid → Earns c X
  located {X : Token} : X.role = r → X.Valid → Located c X
  pair {X Y : Token} : X.role = r → Y.rank ≤ X.rank → X.Valid → Y.Valid → X ≠ Y →
    PairTest c X Y ∧ PairTest c Y X
  roof {x} : owner c.y.hall x.2 = r → roof c.y.hall x.2 → OnRoof c x
  hops : Hops c r

end

/-! ## Strategies by layer -/

class RimIron where
  plan [Zoom] : Coupon → ℕ → Plan

class FlyIron where
  plan [Zoom] : Coupon → ℕ → Plan

class ArcIron where
  plan [Zoom] : Coupon → ℕ → Plan

class BridgeIron where
  plan [Zoom] : Coupon → ℕ → Plan

class MateIron where
  plan [Zoom] : Coupon → ℕ → Plan

class WallIron where
  plan [Zoom] : Coupon → ℕ → Plan

class PoleIron where
  plan [Zoom] : Coupon → ℕ → Plan

variable [RimIron] [FlyIron] [ArcIron] [BridgeIron] [MateIron] [WallIron] [PoleIron]

/-- Slot strategies assembled from the strategy of each layer. -/
class IronCast [Iron] : Prop where
  rim [Zoom] (c i) : Iron.get c ⟨.rim,i⟩ = RimIron.plan c i
  fly [Zoom] (c i) : Iron.get c ⟨.fly,i⟩ = FlyIron.plan c i
  arc [Zoom] (c i) : Iron.get c ⟨.arc,i⟩ = ArcIron.plan c i
  bridge [Zoom] (c i) : Iron.get c ⟨.bridge,i⟩ = BridgeIron.plan c i
  mate [Zoom] (c i) : Iron.get c ⟨.mate,i⟩ = MateIron.plan c i
  wall [Zoom] (c i) : Iron.get c ⟨.wall,i⟩ = WallIron.plan c i
  pole [Zoom] (c i) : Iron.get c ⟨.pole,i⟩ = PoleIron.plan c i

@[instance_reducible]
def tracks : Iron where
  get c X :=
    match X.role with
    | .rim => RimIron.plan c X.index
    | .fly => FlyIron.plan c X.index
    | .arc => ArcIron.plan c X.index
    | .bridge => BridgeIron.plan c X.index
    | .mate => MateIron.plan c X.index
    | .wall => WallIron.plan c X.index
    | .pole => PoleIron.plan c X.index

theorem tracked : @IronCast _ _ _ _ _ _ _ _ _ _ tracks := by
  let := tracks
  constructor <;> intros <;> rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Zinc.tracks
  SmoothBranching.ADS.Ext.Relay.Zinc.tracked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
