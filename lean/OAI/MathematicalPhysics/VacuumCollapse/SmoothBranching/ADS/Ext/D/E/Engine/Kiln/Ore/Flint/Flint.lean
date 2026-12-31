module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core

/-!
# Packet estimates through the slot

Specialization of the carrier estimates to the rays of the atlas.
For F D7, D8 and D10.

Here we work after stripping, so the ray data specify just the momenta,
and we take in the estimates on the primary waves as hypotheses.
We also assume the calibration has already established the solve
and gauge conditions on the subchannels.

All pictures are in the common packet frame; rates and signs from the
normalized Tree conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Elastic Elastic.Taylor Elastic.Taylor.Oven Forge
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b}

def metric (a : Atlas b) (c : a.Cell) (q : K4) :=
  (a.lensAt c).metric b.ann a.lamp q

def bench (a : Atlas b) (c : a.Cell) (r : Ray b.page)
    (x : Chit b.page K) (q : K4) : Bench :=
  ⟨metric a c q, a.graver c r x q⟩

abbrev fee (a : Atlas b) (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) :=
  a.freq r.node * a.weight c r x

/-- One job. -/
structure Cast (a : Atlas b) extends Forge.Bar Part where
  c : a.Cell
  ask : Ask b.page
  x : Part → Chit b.page K
  f : Part → K4 → SW.Lane KC
  price : Part → ℝ

namespace Cast

variable (t : Cast a)

abbrev ray := t.ask.hit
abbrev node := t.ask.node
abbrev lot (i) := bench a t.c (t.ray i) (t.x i)
abbrev old (r) := bench a t.c r
abbrev fee (r) := Flint.fee a t.c r
abbrev sum := ∑ i, t.price i
abbrev sample := (a.design t.c t.node none).edge t.ask.edge

def out (q : K4) : Fin 2 → KC :=
  ∑ u, (∏ i, t.f i q (u i)) • (KC.ofK ∘ a.badge t.c t.node none t.ask.edge u)

def Full (I : Finset Part) : Prop :=
  ∀ q ∈ t.S, SW.Slice axis (t.y I q)

structure Block (I : Finset Part) (l : K4 → Bench) : Prop where
  full : t.Full I
  four (q) (hq : q ∈ t.S) : (l q).rest (t.F I q) = 0
  read (q) (hq : q ∈ t.S) : (l q).read (t.y I q) = 0

def White : Prop := ∀ i q, q ∈ t.S → t.f i q 1 = 0

abbrev univ := (Finset.univ : Finset Part)
abbrev mid (I : Finset Part) : Prop := 2 ≤ I.card ∧ I.card + 2 ≤ univ.card

abbrev n := a.freq t.node

structure Bright : Prop where
  works : a.works t.c t.node.job
  patch : t.S ⊆ Glass.patch
  hot : t.Hot (b.i 50)
  math : t.Estimates (b.i 50)
  bg (q) (hq : q ∈ t.S) : t.g q = (metric a t.c q).map KC.ofK
  x (i) : Bazaar.Small b (t.x i)
  visible (i) : (t.ray i).Visible (t.x i)
  head (i) : t.x i (t.node.date, .head) = 1
  note (i q) (hq : q ∈ t.S) : t.p i q = (t.lot i q).p
  launch (i q) (hq : q ∈ t.S) : Price (t.price i) (t.f i q)
  lead (i q) (hq : q ∈ t.S) :
    Price (t.price i + b.i 13) (t.y {i} q - SW.writeTT (t.lot i q).h (t.f i q))

/-- Proper equations at all proper subchannels of a hard pair (includes
a cut edge). -/
structure Hard : Prop where
  solves (I) (hn : I.Nonempty) (hi : I ≠ univ) : t.Solves I
  full (I) (hn : I.Nonempty) (hi : I ≠ univ) : t.Full I

/-- Receives in the plane frame. Total momentum up to a cheap cash fee. -/
structure Pair (r : Ray b.page) (x : Chit b.page K) : Prop extends Hard t where
  prev : ∃ arm, t.node.prev? = some (r,arm)
  small : Bazaar.Small b x
  visible : r.Visible x
  ne : x ≠ 0
  feature : dims.Feature t.ask.edge
  fee (q) (hq : q ∈ t.S) : Price (-b.i 51) (t.Hz univ q - (t.old r x q).p)
  block : t.Block univ (t.old r x)

/-- Receives at a G slower frequency.
κ measured in packet-frame momentum units. -/
structure Cut (H : ℝ) (κ : K4 → K) : Prop extends Hard t where
  cut : t.node.kind = .cut
  blank : t.White
  high : b.d ≤ H
  scale (q) (hq : q ∈ t.S) : ExactPrice (-H) (κ q)
  slow (q) (hq : q ∈ t.S) : Price (b.i 12) (κ q / t.n)
  fee (q) (hq : q ∈ t.S) : Price (b.i 12) ((κ q)⁻¹ • t.Hz univ q - Pi.single 3 1)

/-- Price-only hypotheses on a star. -/
structure Star : Prop where
  cheap (q) (hq : q ∈ t.S) : Price (-b.i 51) (t.Hz univ q)
  virtual (I) (hi : mid I) : t.Virtual (b.i 35) t.n I
  block (i) : t.Block (univ.erase i) (t.lot i)

/-- Leading hypotheses up to an incident channel. Off to the side stops
short of missing-leg equations. Allow the transverse window gauge (all
we ask is a slice through a direction near the propagation direction). -/
structure Side (L : Finset Part) : Prop extends Star t where
  blank : t.White
  size : mid L
  long (I) (pos : 1 ≤ I.card) (hi : I ⊂ L) : Low (b.i 9) (t.sample.long I)
  sq (I) (pos : 2 ≤ I.card) (hi : I ⊆ L) : Low (b.i 9) (t.sample.square I)
  incident : t.sample.long L = 0
  full (I) (pos : 2 ≤ I.card) (hi : I ⊂ L) : t.Full I
  gauge (q) (hq : q ∈ t.S) :
    ∃ r, Price (b.i 12) (t.k t.n L q - r) ∧
      SW.Slice ((t.g q)⁻¹ *ᵥ r) (t.y L q)

abbrev diff (F : KM) : Fin 2 → KC := ![F 1 1 - F 2 2, 2 * F 1 2]

def color (i : Part) (q : K4) : KC := t.f i q 0
def tag : Fin 2 → K := a.badge t.c t.node none t.ask.edge 0

/-- Leading estimates. Also rough size for star proper coefficients. -/
structure Reading : Prop where
  old {r x} (h : t.Pair r x) (q) (hq : q ∈ t.S) :
    Price (t.sum + b.i 11)
      (KC.ofK (-(2 * t.fee r x) / t.n^3) •
        (t.old r x q).test (t.F univ q) - t.out q)
  cut {H κ} (h : t.Cut H κ) (q) (hq : q ∈ t.S) :
    let F := KC.ofK (κ q / t.n^3) • t.pre univ q
    Price (t.sum - b.i 11) F ∧
    Price (t.sum + H / 2) (F *ᵥ t.k (κ q) univ q) ∧
    Price (t.sum + 100*b.i 11)
      ((2 : KC) • diff F + (∏ i, t.color i q) • (KC.ofK ∘ t.tag))
  priceTag (cut : t.node.kind = .cut) : Price (-b.i 11) t.tag
  price (h : t.Star) (I) (hn : I.Nonempty) (hi : I ≠ univ) (q) (hq : q ∈ t.S) :
    Price ((∑ i ∈ I, t.price i) - b.i 40) (t.y I q)
  half {L} (h : t.Side L) (q) (hq : q ∈ t.S) :
    Price ((∑ i ∈ L, t.price i) + b.i 11)
      (t.y L q 0 0 + KC.ofK (t.sample.optic L 0) * ∏ i ∈ L, t.color i q)

end Cast

abbrev rate (b : Book) (n : Node b.page) : ℝ :=
  Rung.freq * b.d + ((n.date.val : ℝ) + 1) * b.i 16

structure Works (a : Atlas b) : Prop where
  freq (n) : ExactPrice (-rate b n) (a.freq n)
  fee_lifts (r) : Lifts (fun p : a.Cell × Chit b.page K => fee a p.1 r p.2)
  fee {c r x} (hw : a.works c r.node.job) (hx : Bazaar.Small b x) (hv : r.Visible x)
    (hne : x ≠ 0) :
    Price (-rate b r.node - b.i 15) (fee a c r x) ∧
    Low (-rate b r.node + b.i 15) (fee a c r x)
  reads (t : Cast a) (h : t.Bright) : t.Reading

end

open ZoomCalc Place Elastic

class Theory : Prop where
  works [Request] [Design] [Forecast] [FrameTheory] [Symbol.Boards] [Zoom]
    {b : Book} {a : Atlas b} {r} {s : Sprite b r} {o tests}
    (h : a.Credential s o tests)
    (hp : ∀ n, ScopeGlass.Prints a n) :
    Works a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint
