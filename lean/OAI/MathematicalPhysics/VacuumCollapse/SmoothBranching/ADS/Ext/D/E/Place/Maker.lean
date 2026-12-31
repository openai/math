module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Bite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast

/-!
# Building an atlas of packets

Interface for choosing, in one calendar, all the annular E packets of
a year. Inputs are the geometry, touch battery and larger G roll. Output
is data for `Venue`, with certificates for:

* geometry, probes and phase setup;
* blade speeds for local combinations and their tag shifts;
* phase, axis decks, payments and their fees;
* exit catalog.

See the end of the file, `Atlas.Record`, `Atlas.Credential`, `Maker`.
`Atlas.Link` gives the conversion between layers and prices.
Notation as in `Material` for phase units.

All at one zoom (also asserts joint lifts over the cell table). Cf.
ADS `dann` and F chapter D.

## Preambles on the larger packets

Touch battery, and an input patch of a G tone. `Sprite` carries G poses.
On a patch that is bright enough, it speaks a linear phase per digit string.
In particular, we will need it on the narrow G patch **and** need an
extension to a broader patch for Taylor approximation, retaining affine
slopes on whole fibers of the narrow patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G.Head

variable [Request] [Design] [Forecast] [Zoom]

namespace Book

/-- Preamble. -/
structure Ready (b : Book) : Prop where
  width : b.w = fare b.yr
  regular : b.ann.Regular b.w
  lam : Price (-b.w) b.lam
  mz_int : IntK b.mz
  mz_pos : 0 < b.mz
  mz : Price (-b.w) b.mz
  time_int : IntK b.yr.time.inherited⁻¹
  time_pos : 0 < b.yr.time.inherited
  time : Price 0 b.yr.time.inherited

abbrev Family (b : Book) (tests : List Touch.Test) :=
  Touch.Family tests b.ann b.lam b.mz b.w

end Book

/-- Choice of poses as a function of the point in pocket coordinates. -/
structure Sprite (b : Book) (r : Roll b.page K) where
  anchor : G.Hue b.page → K4 → DSL.Coord K

namespace Sprite

/-- A G phase bound, allowing the slow frequency exponents. -/
abbrev cost (b : Book) := b.d * c 12.3

/-- Illumination for activation: use the G pad, also accounting for the launch
shine and the canvas. Read at a pocket point. -/
def pad (b : Book) (r : Roll b.page K) (h : G.Hue b.page) (p : K4) :=
  let w := r.wing h
  let x := b.ann.pocketChart p
  w.chart.pad x * ∑ j,
    w.chart.share j x * w.shine (w.chart.back j x).1 * w.canvas (w.chart.back j x)

variable {b : Book} {r : Roll b.page K} (s : Sprite b r)

def speaks (h : G.Hue b.page) (a : G.Pool b.page) (d : Row b.page K) (p : K4) : K :=
  r.music h d.hard (s.anchor h p) +
    (2 * K.pi) * d.mask * (r.mask h (s.anchor h p).1 - r.pool a)

/-- Stable on a sufficiently bright window. No need for joint lifts
on the broad extension. -/
structure Tone (y : K) (h : G.Hue b.page) : Prop where
  pos {p} : p ∈ Glass.window b.d y →
    (r.chart h).pos (s.anchor h p) = b.ann.pocketChart p
  lit {p} : p ∈ Glass.window b.d y → r.Lit h (s.anchor h p)
  broad (a d) : ∃ f : K4 → K,
    Set.EqOn (s.speaks h a d) f (Glass.window b.d y) ∧
    Hol f (disc (0.1*b.d) (Glass.center y)) ∧
    ((∀ i, Price 0 (d.write i)) →
      ∀ p ∈ disc (0.1*b.d) (Glass.center y), Price (-cost b) (f p - f (Glass.center y)))
  hol (a d) : Hol (s.speaks h a d) (Glass.window b.d y)
  affine (a d) : ∃ t₁ z₁ : K, ∀ p ∈ Glass.window b.d y, ∀ t z,
    s.speaks h a d (slide t z p) = s.speaks h a d p + t₁ * t + z₁ * z
  deck (a d) : (∀ i, IntK (d.write i)) →
    ∀ p ∈ Glass.window b.d y, ∀ t z, Turn (t*b.ann.pocketUnit*b.ann.red) →
      Turn (z*b.ann.pocketUnit/3*b.mz) →
        Turn (s.speaks h a d (slide t z p) - s.speaks h a d p)

/-- Complete certificate. We may use cutoff values on pad between
.75 and .78 for activation in a calendar cell. -/
structure Clear : Prop where
  pad (h) : LiftsOn (pad b r h) b.ann.pocketBand
  anchor (h) : LiftsOn (s.anchor h) b.ann.pocketBand
  speaks (h a d) : LiftsOn (s.speaks h a d) b.ann.pocketBand
  approx {y h} : y ∈ Glass.eyes b.ann → ∀ p ∈ Glass.window b.d y,
    (0.749 ≤ Sprite.pad b r h p ∨ 0.749 ≤ Sprite.pad b r h (Glass.center y)) →
    |Sprite.pad b r h p - Sprite.pad b r h (Glass.center y)| ≤ 0.001
  tone {y h} : y ∈ Glass.eyes b.ann → 0.75 ≤ Sprite.pad b r h (Glass.center y) → s.Tone y h

end Sprite

namespace Atlas

variable {b : Book} (a : Atlas b)

/-! ## Activation -/

/-- Schedule cut jobs according to illumination at that color. -/
structure Active {r : Roll b.page K} (s : Sprite b r) : Prop where
  tone {c} (t) : a.works c (.cut t) → s.Tone (a.y c) t.1
  pad {c} (t) : a.works c (.cut t) →
    ∀ p ∈ Glass.window b.d (a.y c), 0.75 ≤ Sprite.pad b r t.1 p
  schedule {c} (t) : a.purpose c = .cut →
    ∀ p ∈ Glass.window b.d (a.y c), 0.78 ≤ Sprite.pad b r t.1 p → a.works c (.cut t)

/-! ## Catalog -/

/-- A catalog containing labels and phases on old rays used near the splitting. -/
structure License (C : F.Fan.Cast) : Prop where
  lamp : C.lamp = a.lamp
  lens : C.glass = a.lens
  clear : C.Clear b.yr b.ann b.mz b.lam b.w
  coin {c} (r) : a.works c r.node.job → ∀ x, r.Visible x → x ≠ 0 →
    (∀ i, IntK (x i) ∧ Price (-b.i 4) (x i)) → a.coin c r x ≠ 0
  claim {c} (r) (σ : K) : a.works c r.node.job → |σ| = 1 →
    ∃ R : C.Ray,
      C.sign R = σ ∧ C.eye R = a.y c ∧ C.vz R = (a.line c r).vZ ∧
      C.vx R = (a.line c r).vX ∧ C.bias R = a.bias c r ∧ C.slot R = a.pulse c r.node.job ∧
      ∀ x : Chit b.page K, r.Visible x → (∀ i, IntK (x i) ∧ Price (-b.i 3) (x i)) →
        ∃ u : C.Label,
          C.ray u = R ∧ C.len u ≤ 1 ∧ C.ax u = a.coin c r x ∧
          ∀ (ξ : K), ∀ p ∈ Glass.window b.d (a.y c),
            (2*K.pi) * (C.phase u).value C.lamp (C.pane R) ξ p = a.note c r x ξ p

/-! ## Phase certificate -/

open MvPolynomial
open scoped Matrix

/-- Momentum on a single leg with clock cover fixed. -/
def graver (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) (q : KV 4) : KV 4 :=
  let l := a.line c r
  let p := l.chirp a.lamp.τ
  let dpi := ![0, 0, eval (Glass.xs q) (pderiv 0 p), eval (Glass.xs q) (pderiv 1 p)]
  let shear := ![x ⬝ᵥ l.shearA, 0, x ⬝ᵥ l.shearX, x ⬝ᵥ l.shearS]
  (a.freq r.node * a.weight c r x) • (l.momentum + dpi) + a.lamp.τ^13 • shear

def bell (c : a.Cell) (y : Slate b.page K) (q : KV 4) : KV 4 :=
  ∑ r, a.graver c r (y r) q

/-- Phase as a function of Penrose coordinates, excluding cover-time term. -/
def tel (c : a.Cell) (y : Slate b.page K) (q : KV 4) : K :=
  ∑ r, y r ⬝ᵥ (a.line c r).notes a.lamp.τ (a.freq r.node) 0 q

def timer (c : a.Cell) (y : Slate b.page K) : K :=
  ∑ r, y r ⬝ᵥ (a.line c r).tick

/-- Axial frequency in computational longitude. -/
def toll (c : a.Cell) (y : Slate b.page K) : K :=
  ∑ r, a.coin c r (y r)

/-- Claims about one docket, independent of sign, shifts or witnesses. -/
structure Bells : Prop where
  tel : Lifts (fun v : a.Cell × Slate b.page K × KV 4 => a.tel v.1 v.2.1 v.2.2)
  bell : Lifts (fun v : a.Cell × Slate b.page K × KV 4 => a.bell v.1 v.2.1 v.2.2)
  hol (c) : Hol (Function.uncurry (a.tel c)) Set.univ
  hol_bell (c) : Hol (Function.uncurry (a.bell c)) Set.univ
  gradient (c y q v) : difZ (a.tel c y) q v = a.bell c y q ⬝ᵥ v
  slide_bell (c y q t z) : a.bell c y (slide t z q) = a.bell c y q
  slide_tel (c y q t z) : a.tel c y (slide t z q) =
    a.tel c y q + a.bell c y q 0 * t + a.bell c y q 1 * z
  toll (c y q) :
    (a.lensAt c).tc.frequency b.ann (a.toll c y) * a.lamp.τ^13 =
    a.bell c y q 0 + a.lamp.τ^3 * a.bell c y q 1

/-- Charge per unit computational axial frequency on a pocket step. -/
abbrev unit (b : Book) : K := b.ann.pocketUnit / 3

/-- Window in pocket variables, entire fibers. -/
abbrev window (c : a.Cell) := Glass.window b.d (a.y c)

/-- Bell estimates for a relevant phase. This does not assume visibility,
integrality, or any pattern behind the phase. -/
structure Ticket (c : a.Cell) (j : Job b.page) (y : Slate b.page K) : Prop where
  listen (ξ p) :
    a.theme c y ξ p = a.tel c y (a.unroll c j ξ p) + a.time c j ξ p * a.timer c y
  slide (ξ) {p} : p ∈ a.window c → ∀ t z, a.theme c y ξ (T.Glide.slide t z p) =
    a.theme c y ξ p + t * a.timer c y + z * unit b * a.toll c y
  toll : (∀ r i, IntK (y r i)) → IntK (a.toll c y / b.mz)
  time : (∀ r i, IntK (y r i)) → IntK (a.timer c y / b.timeUnit)

/-- Estimate of one bell, and calibration. -/
structure ClearTone (c : a.Cell) (y : Slate b.page K) : Prop where
  blade : Price (-b.i 21) (a.blade c y)
  bell {q} : q ∈ Glass.patch →
    Price (0.1*b.d) (a.base⁻¹ • a.bell c y q - a.blade c y)
  longitude {q} : q ∈ Glass.patch →
    Price (0.9*Rung.freq*b.d) (a.bell c y q 0 / a.base - a.blade c y 0)
  timer : Price (-(0.01*Rung.freq*b.d)) (a.timer c y)

/-- Certificate about bell phases. -/
structure Receipt (c : a.Cell) (j : Job b.page) : Prop where
  ticket {y} : Slate.Owned y j → a.Ticket c j y
  clear {y} : Slate.Owned y j → Price (-b.i 4) y → a.ClearTone c y
  eik {r : Ray b.page} : r.node.job = j → ∀ {x}, Price (-b.i 4) x →
    ∀ q ∈ Glass.patch,
      let G := (a.lensAt c).metric b.ann a.lamp q
      let k := a.graver c r x q
      Price (0.1*b.d) ((k ⬝ᵥ (G⁻¹ *ᵥ k)) / a.base)

/-! ## Exit clearance -/

/-- Some extra room in the exit clause of `Venue`. -/
structure Gap (c : a.Cell) (j : Job b.page) : Prop where
  tall {n : Node b.page} : n.job = j → 0.12 * b.δ^2 ≤ a.depth (a.birth c n)
  exit {r r' : Ray b.page} : r.node.job = j → r'.node.job = j → ∀ {q}, q ∈ Glass.patch →
    |a.deep c q| ≤ 1e-4 * b.δ^2 →
    |a.intercept c r q| ≤ a.stretch⁻¹ → |a.intercept c r' q| ≤ a.stretch⁻¹ → r = r'
  slope {r : Ray b.page} : r.node.job = j → (a.line c r).vX ≺ₖ a.stretch

end Atlas

/-! ## Probe tests -/

open Voltage

/-- Probes. The cut tests may use a target velocity (X then Z) when
the cut layout is the feature part of a pair, i.e., for transactions
targeting a pre-existing ray. -/
structure Assay where
  star : Surface .star 2
  cut : Option (K × K) → Surface .cut 2
  cloth : Surface .square 2
  storm : Touch.Chart → Storm 2

namespace Assay

variable {b : Book} (o : Assay)

def screen (v : Option (K × K)) : Screen 2
  | .star => o.star
  | .cut => o.cut v
  | .square => o.cloth
  | _ => 0

/-- Well-formedness, for the provided touch family tc. -/
structure Ready (b : Book) (tc : KV 4 → Touch.Chart) : Prop where
  star : o.star.Valid
  cut (v) : (o.cut v).Valid
  cloth : o.cloth.Valid
  read : Surface.Readable (o.cut ∘ some)
  storm (y) : y ∈ Glass.eyes b.ann → (o.storm (tc (Glass.center y))).Valid
  readable {C : Tablet} (ys : C → K) : Lifts ys → (∀ c, ys c ∈ Glass.eyes b.ann) →
    Storm.Readable (fun c => o.storm (tc (Glass.center (ys c))))

end Assay

namespace Atlas

variable {b : Book} (a : Atlas b)

/-- Screen indices (Z then X for pixels, as for covectors). -/
def indices : Job b.page → K × K
  | .star _ p => (p.1.val + 1, p.2.val + 1)
  | _ => (0, 0)

/-- Charge assignment for optical foils. -/
def charge (t : Tag) : K :=
  a.hush ^ ((Fintype.equivFin Tag t).val + 1)

def scale : K := a.lamp.D / b.dial.pi

def form [FrameTheory] (c : a.Cell) : Song.Form K :=
  fun k => Matrix.of (FrameTheory.copattern.specialize
    ((a.lensAt c).tc.germ b.ann b.lam) k)

def currency (c : a.Cell) : K := (a.lensAt c).tc.frequency b.ann b.mz

def old (c : a.Cell) (n : Node b.page) : Option (K × K) :=
  n.prev?.map (fun p => ((a.line c p.1).vX, (a.line c p.1).vZ))

abbrev lines (c : a.Cell) (n : Node b.page) : Bazaar.Lines n :=
  fun i => a.line c (n.ray i)

/-- Prepared packet. -/
structure ReadyLine [FrameTheory] (c : a.Cell) (r : Ray b.page) : Prop where
  pilot : Price 0 (a.line c r).pilot
  close (i) : Price (b.i 13)
    ((a.line c r).level i - if i = (r.node.date, .head) then (a.line c r).pilot else 0)
  shearA (i) : Price 0 ((a.line c r).shearA i / b.boost r.node.date)
  shearX (i) : Price 0 ((a.line c r).shearX i / b.boost r.node.date)
  visible (i) : ¬r.Sees i →
    (a.line c r).level i = 0 ∧ (a.line c r).shearA i = 0 ∧
    (a.line c r).shearX i = 0 ∧ (a.line c r).extra i = 0 ∧
    (a.line c r).tick i = 0
  curve {k} : 1 ≤ k → k ≤ height →
    ((a.line c r).curve k).totalDegree ≤ Song.cap k ∧
    ∀ v, Price (-b.i 10) (((a.line c r).curve k).coeff v)
  null (k) : k ≤ height →
    Song.eik (a.form c) (a.line c r).vX (a.line c r).vZ (a.line c r).curve k = 0

/-- Speed guarantee including offsets from a single earlier ray. -/
def Before (c : a.Cell) (n₁ n₂ : Node b.page) : Prop :=
  n₁.date ≤ n₂.date ∧ ∀ i x, Bazaar.Small b x →
    Bazaar.Speed b n₂ (a.lines c n₂)
      ((b.boost n₁.date / b.boost n₂.date * a.weight c (n₁.ray i) x) •
        (a.lines c n₁ i).momentum)

/-- Guarantees for one node. -/
structure Prepared [FrameTheory] (o : Assay) (c : a.Cell) (n : Node b.page) : Prop where
  conserved (e) : dims.bill (fun i => (a.lines c n i).pilot • (a.lines c n i).momentum) e = 0
  optic : n.kind = .star →
    Bazaar.Optic b n (a.lines c n) a.scale a.charge (indices n.job).2 (indices n.job).1
  speed : Bazaar.Speed b n (a.lines c n) 0
  tuned : (o.screen (a.old c n)).Tuned b (a.lines c n)
  stable : (o.storm (a.lensAt c).tc).Stable b a.lamp.τ n.date (a.lines c n) (a.form c) (a.currency c)
  fabric (f : dims.Fiber n.kind) (s : dims.Stripe) (j) :
    let e := dims.stitch f s
    let L := a.lines c n
    dims.bill (fun i => (L i).level j • (L i).momentum) e = 0 ∧
    (∀ k, 1 ≤ k → k ≤ height → dims.bill (fun i => (L i).level j • (L i).curve k) e = 0) ∧
    dims.bill (fun i => (L i).shearA j) e = (if j = (n.date, .cash) then a.currency c else 0) ∧
    dims.bill (fun i => (L i).shearX j) e = 0 ∧
    dims.bill (fun i => (L i).shearS j) e = 0

/-! ## Blade speeds -/

/-- Ray clusters: the labels that could occur in one packet chamber or
at the crossing of two rays. `dates` restricts the dates used. -/
def Cluster {m : Menu} (y : Slate m K) (j : Job m) (dates : Set (Date m)) : Prop :=
  (∃ n : Node m, n.job = j ∧ n.date ∈ dates ∧ y.In n.wing) ∨
  (∃ r s : Ray m, r.node.job = j ∧ s.node.job = j ∧
    r.node.date ∈ dates ∧ s.node.date ∈ dates ∧ y.In {r, s})

/-- Speed separation. Given a code, only use its first slate component,
assumed paid for on cluster(s).

For the pole longitude, require a special budget on the leading half-color
digits; it allows the optical charge estimate.

No such restriction needed for non-pole or square separation. Moreover,
the latter separations are stable under active tag shears.
-/
structure Sharp (c : a.Cell) (j : Job b.page) (y : Slate b.page K)
    (e : Code b.page K) : Prop where
  square : ¬e.Single → Low (b.i 21) (Bazaar.square (a.blade c e.1))
  long : ¬e.Pole → Low (b.i 21) (a.blade c e.1 0)
  pole : e.Pole →
    (e.color (j.date, .head) ≺ₖ K.sqrt a.hush) →
    (∀ t, e.color (j.date, .foil t) ≺ₖ K.sqrt a.hush) →
    let p := a.blade c e.1
    Low (b.i 21) (p 0 / a.scale) ∧
    Price 0 ((a.scale / p 0) • p) ∧ Price 0 (a.scale/p 0 * p 1 / Bazaar.thin b)
  shift (d : Date b.page) (src) (h) :
    Cluster y j (Set.Iic d) →
    (src = .head ∨ (src = .knot ∧ j.kind = .cut ∧ d = 0)) →
    (∀ t, Price (-b.i 3) (h j t)) →
    let p := a.blade c e.1
    let p' := a.blade c (Code.shift d src h e).1
    (¬e.Single → Price (b.i 11) (Bazaar.square p' / Bazaar.square p - 1)) ∧
    (¬e.Pole → Price (b.i 11) (p' 0 / p 0 - 1)) ∧
    (e.Pole → j.date < d → p' = p)

/-- Speed guarantees on cluster charges and on individual weights. -/
structure Blades (c : a.Cell) (j : Job b.page) : Prop where
  sharp (y e) :
    Cluster y j Set.univ → y.Visible → (Fund.fixed _ (-b.i 3)).Backs y →
    e.1 = rect y → e.1 ≠ 0 →
    a.Sharp c j y e
  weight (r x) :
    r.node.job = j → r.Visible x → Bazaar.Small b x → x ≠ 0 →
    Low (b.i 15) (a.weight c r x)

/-! ## Payments -/

variable {r : Roll b.page K}

/-- Debt to the G chart (using the additive representatives); in radians.
Includes a reference mask position for this cut job. -/
def loan (s : Sprite b r) : Job b.page → Slate b.page K → KV 4 → K
  | .cut t, y => s.speaks t.hue t.pool (t.copy (Slate.cut t y))
  | _, _ => 0

/-- Error after charging the G claim and the axial fee. -/
def tip (s : Sprite b r) (c : a.Cell) (j : Job b.page)
    (y : Slate b.page K) (ξ : K) (p : KV 4) : K :=
  a.theme c y ξ p - a.theme c (rect y) ξ p -
    Slate.cash y * b.mz * unit b * p 1 - loan s j y p

/-- Settling in physical phase. -/
structure Change (s : Sprite b r) (c : a.Cell) (j : Job b.page) (y : Slate b.page K) : Prop where
  timer : a.timer c (rect y) = 0
  copy_free : Slate.copy y = 0 → ∀ ξ p,
    a.theme c y ξ p =
      a.theme c (rect y) ξ p + a.bar c j (b.mz * Slate.cash y) ξ p
  hol : Hol (Function.uncurry (a.tip s c j y)) (Set.univ ×ˢ a.window c)
  slide (ξ) {p} : p ∈ a.window c → ∀ t z, a.tip s c j y ξ (T.Glide.slide t z p) =
    a.tip s c j y ξ p
  price : Price (-b.i 4) y → ∀ {ξ}, Price 0 ξ →
    ∀ p ∈ a.window c, Price (0.1*b.d) (a.tip s c j y ξ p)

/-! ## Readout on the calendar and pocket layers -/

section

/-- Vertical spatial variable which projects through the axial coordinate. -/
def vert (q : KV 4) : K := q 1 - a.lamp.τ^3 * q 0

/-- Axial displacement of a vertical-variable-preserving unit step. -/
def ax (c : a.Cell) : K := (a.lensAt c).C * a.lamp.τ^13

/-- Pocket shift by axial distance z, acting in Penrose coordinates. -/
def tram (c : a.Cell) (z : K) (q : KV 4) : KV 4 :=
  slide (z / a.ax c) (a.lamp.τ^3 * (z / a.ax c)) q

/-- Recover the pocket point from Penrose coordinates and cover time. -/
def send (c : a.Cell) (u : K) (q : KV 4) : KV 4 :=
  slide u 0 ((a.lensAt c).port q)

/-- Recover the clock coordinate. -/
def mark (c : a.Cell) (j : Job b.page) (q : KV 4) : K :=
  a.reference c j ((a.lensAt c).port q)

/-- Correspondence pocket with clock vs Penrose with cover time.
Only on the window under discussion. Includes estimates, with generous
slack in the prices of errors. -/
structure Link (c : a.Cell) (j : Job b.page) (ξ : K) (p : KV 4) (u : K) (q : KV 4) :
    Prop where
  pocket : p ∈ a.window c
  patch : q ∈ Glass.patch
  time : a.time c j ξ p = u
  unroll : a.unroll c j ξ p = q
  mark : a.mark c j q = ξ
  send : a.send c u q = p
  slip : Price (0.25*b.d) (ξ - a.pulse c j + (a.lensAt c).A * a.lamp.L * a.vert q)
  drift : Price 0 (a.vert q) →
    Price (0.8*b.d) (p 0 - u) ∧ Price (0.8*b.d) (p 1 - a.ax c * q 0)
  step :
    Price (0.9*b.d) (p 0 - u - (a.lensAt c).stepT a.lamp (q 0) (q 1)) ∧
    Price (0.9*b.d) (p 1 - (a.lensAt c).stepZ a.lamp (q 0) (q 1))
  pulse {x} : x ≤ 0.2*b.d →
    (Price x (ξ - a.pulse c j) ↔ Price (b.clock + x) (a.vert q))
  vert : Price 0 ξ → Price 0 (a.vert q)
  depth : Price (2.9*b.d) (p 2 - a.deep c q)
  angle : Price (1.9*b.d) (p 3 - a.y c - a.lamp.D * (a.lensAt c).β * q 3)
  day : Price (0.2*b.d) (a.day p - a.penDay c q)

/-- High-width equivalences between two records. -/
structure Gauge (c : a.Cell) (ξ : K) (p : KV 4) (u : K) (q : KV 4)
    (ξ' : K) (p' : KV 4) (u' : K) (q' : KV 4) (x : ℝ) : Prop where
  spatial :
    High (2*b.d + x) (p 2 - p' 2) ∧ High (b.d + x) (p 3 - p' 3) ↔
      High x (q 2 - q' 2) ∧ High x (q 3 - q' 3)
  pulse :
    High x (ξ - ξ') ↔ High (b.clock + x) (a.vert q - a.vert q')
  fibers : Price 0 (a.vert q - a.vert q') →
    (High x (p 0 - p' 0) ↔ High x (u-u')) ∧
    (High x (p 1 - p' 1) ↔ High x (a.ax c * (q 0 - q' 0)))

/-- Metered round trip, including slides and arc domains. -/
structure Meter : Prop where
  read {c} (j ξ) {p} : p ∈ a.window c →
    a.Link c j ξ p (a.time c j ξ p) (a.unroll c j ξ p)
  write (c j u) {q} : q ∈ Glass.patch →
    a.Link c j (a.mark c j q) (a.send c u q) u q
  time (c j ξ p t z) : a.time c j ξ (slide t z p) = a.time c j ξ p + t
  unroll {c} (j ξ) {p} : p ∈ a.window c → ∀ t z,
    a.unroll c j ξ (slide t z p) = a.tram c z (a.unroll c j ξ p)
  mark (c j z q) : a.mark c j (a.tram c z q) = a.mark c j q
  send (c u q t z) :
    a.send c (u+t) (a.tram c z q) = slide t z (a.send c u q)
  vert (c z q) : a.vert (a.tram c z q) = a.vert q
  gauge {c j ξ p u q ξ' p' u' q' x} :
    a.Link c j ξ p u q → a.Link c j ξ' p' u' q' → x ≤ 0.2*b.d →
    a.Gauge c ξ p u q ξ' p' u' q' x
  hol_time (c j) : Hol (Function.uncurry (a.time c j)) (Set.univ ×ˢ a.window c)
  hol_unroll (c j) : Hol (Function.uncurry (a.unroll c j)) (Set.univ ×ˢ a.window c)
  hol_mark (c j) : Hol (a.mark c j) Glass.patch
  hol_send (c) : Hol (Function.uncurry (a.send c)) (Set.univ ×ˢ Glass.patch)

/-- Joint lifts for formulas. -/
structure View : Prop where
  frame : Lifts (fun c => (a.lensAt c).tc.frame)
  ratio : Lifts (fun c => (a.lensAt c).tc.ratio)
  α : Lifts (fun c => (a.lensAt c).α)
  β : Lifts (fun c => (a.lensAt c).β)
  κ : Lifts (fun c => (a.lensAt c).κ)
  A : Lifts (fun c => (a.lensAt c).A)
  B : Lifts (fun c => (a.lensAt c).B)
  C : Lifts (fun c => (a.lensAt c).C)
  port : LiftsOn (fun v : a.Cell × KV 4 => (a.lensAt v.1).port v.2) (Set.univ ×ˢ Glass.patch)
  back : LiftsOn (fun v : a.Cell × KV 4 => (a.lensAt v.1).back v.2)
    {v | v.2 ∈ a.window v.1}
  time : Lifts (fun v : a.Cell × Job b.page × K × KV 4 => a.time v.1 v.2.1 v.2.2.1 v.2.2.2)
  unroll : LiftsOn
    (fun v : a.Cell × Job b.page × K × KV 4 => a.unroll v.1 v.2.1 v.2.2.1 v.2.2.2)
    {v | v.2.2.2 ∈ a.window v.1}
  mark : LiftsOn (fun v : a.Cell × Job b.page × KV 4 => a.mark v.1 v.2.1 v.2.2)
    (Set.univ ×ˢ Set.univ ×ˢ Glass.patch)
  send : LiftsOn (fun v : a.Cell × K × KV 4 => a.send v.1 v.2.1 v.2.2)
    (Set.univ ×ˢ Set.univ ×ˢ Glass.patch)
  note : LiftsOn
    (fun v : a.Cell × Ray b.page × Chit b.page K × K × KV 4 =>
      a.note v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
    {v | v.2.2.2.2 ∈ a.window v.1}
  theme : LiftsOn
    (fun v : a.Cell × Slate b.page K × K × KV 4 =>
      a.theme v.1 v.2.1 v.2.2.1 v.2.2.2)
    {v | v.2.2.2 ∈ a.window v.1}
  bar : LiftsOn
    (fun v : a.Cell × Job b.page × K × K × KV 4 =>
      a.bar v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
    {v | v.2.2.2.2 ∈ a.window v.1}
  blade : Lifts (fun v : a.Cell × Slate b.page K => a.blade v.1 v.2)
  coins : Lifts a.coins
  coin : Lifts (fun v : a.Cell × Ray b.page × Chit b.page K =>
    a.coin v.1 v.2.1 v.2.2)
  toll : Lifts (fun v : a.Cell × Slate b.page K => a.toll v.1 v.2)

end

/-- A few price and size facts. -/
structure Tariff : Prop where
  f : 0 < b.f
  w : 0 < b.w
  d : 0 < b.d
  δ_pos : 0 < b.δ
  δ : ExactPrice b.d b.δ
  dilation : ExactPrice b.d a.lamp.D
  base : ExactPrice (-(Rung.freq * b.d)) a.base
  stretch : ExactPrice 0 a.stretch
  hush : ExactPrice 0 a.hush
  time_pos : 0 < b.timeUnit
  scale : ExactPrice (b.d - Depth.pitch b.yr.x) a.scale
  boost_price (d) : Price (-b.i 19) (b.boost d)
  boost_low (d) : Low 0 (b.boost d)
  a_low : Low b.w b.ann.a
  red : ExactPrice 0 b.ann.red
  unit_price : Price (-(2*b.w)) b.ann.pocketUnit
  unit_low : Low (2*b.w) b.ann.pocketUnit
  mz : Low 0 b.mz
  cash_price : Price (-b.i 0) (b.mz * unit b)
  cash_low : Low (b.i 0) (b.mz * unit b)
  ax (c) : ExactPrice (13*b.d/5) (a.ax c)
  α (c) : ExactPrice 0 (a.lensAt c).α
  β (c) : ExactPrice 0 (a.lensAt c).β
  κ (c) : ExactPrice 0 (a.lensAt c).κ
  A (c) : ExactPrice 0 (a.lensAt c).A
  B (c) : Price 0 (a.lensAt c).B
  C (c) : ExactPrice 0 (a.lensAt c).C

/-! ## Assembly -/

variable [FrameTheory]

/-- Preliminary credentials. These include the results from the probes
and the exact and approximate phase payments, but not yet all the
consequences for clustered blade speeds and for exit. -/
structure Record (s : Sprite b r) (o : Assay) (tests : List Touch.Test) : Prop extends
    a.Venue, a.Active s, a.Bells where
  ready : b.Ready
  tariff : a.Tariff
  view : a.View
  meter : a.Meter
  sprite : s.Clear
  furnishes :
    ∃ tc, b.Family tests tc ∧ Glass.Readable b.ann b.w b.lam tc ∧
      Glass.ArrayOK b.ann b.w b.d b.lam tc a.lamp
        FrameTheory.pattern FrameTheory.copattern a.lens
  cap (c u) {k} : 1 ≤ k → k ≤ height →
    ((a.line c u).curve k).totalDegree ≤ Song.cap k
  light (c) : (o.storm (a.lensAt c).tc).Lit b a.lamp.τ
  gap {c j} : a.works c j → a.Gap c j
  receipt {c j} : a.works c j → a.Receipt c j
  change {c j y} : a.works c j → Slate.Owned y j → a.Change s c j y
  remnant {c j y} : a.works c j → Slate.Owned y j → Price (-b.i 4) y →
    Price (0.5*Rung.freq*b.d) (a.blade c y - a.blade c (rect y))
  line {c} (u : Ray b.page) : a.works c u.node.job → a.ReadyLine c u
  prepared {c} (n) : a.works c n.job → a.Prepared o c n
  order {c} {n n'} : a.works c n.job → n'.job = n.job → n ≠ n' →
    a.Before c n n' ∨ a.Before c n' n

/-- Full credentials for an atlas. -/
structure Credential (s : Sprite b r) (o : Assay) (tests : List Touch.Test) : Prop extends
    a.Record s o tests where
  blades {c j} : a.works c j → a.Blades c j
  license : ∃ C, a.License C

end Atlas

/-- Cutting speed and exit conclusions out of preliminary credentials. -/
class Cutter [Request] [Design] [Forecast] [FrameTheory] : Prop where
  cut [Zoom] {b r} {s : Sprite b r} {o tests} {a : Atlas b} :
    a.Record s o tests → a.Credential s o tests

/-- Maker of an atlas, given the geometry, larger-scale packet poses
and probes. -/
class Maker [Request] [Design] [Forecast] [FrameTheory] : Prop where
  openAtlas [Zoom] {b} : Book.Ready b →
    ∀ {tests tc}, b.Family tests tc →
    ∀ {r} (s : Sprite b r), s.Clear →
    ∀ o : Assay, o.Ready b tc →
    ∃ a : Atlas b, a.Credential s o tests

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
