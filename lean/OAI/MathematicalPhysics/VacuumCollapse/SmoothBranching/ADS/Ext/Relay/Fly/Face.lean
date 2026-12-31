module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story

/-!
# Glider connectors

Geometry of the A layer of the relay, cf. ADS `rgeo`.
These pencils carve out through-regions joining the pockets by short
and long glider arcs. For some of the coverage *inside* the pockets,
one can afford to play pencils that actually stop short of full length
(there's a handoff to other layers). We'll make a distinction between
the score for the through-region and this shortening of the actual
lamps.

A slight complication is that these arcs have to be realized for
slightly different metrics from the original ones. We still describe
the entire construction (including motions back toward the hinge) in
the stationary annulus geometry. There will be a single diffeomorphism
to actual positions; in particular, in a region around the marked
level there will be *no* change. Call the stationary positions
"views".

This file: vocabulary, K only. The depth and angles used in all
these definitions (including scores) are always in view coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

/-- Four arcs on the glider circuit, named after their hinge locations
(in order 0, π/2, π, 3π/2). -/
inductive Leg
  | right
  | north
  | left
  | south
deriving DecidableEq, Inhabited

def Leg.rev : Leg → Leg
  | .north => .south
  | .south => .north
  | .right => .right
  | .left => .left

variable [Zoom]

/-- Hinge position (chart s coordinate). -/
def Leg.hinge : Leg → K
  | .right => 0
  | .north => K.pi/2
  | .left => K.pi
  | .south => 3*K.pi/2

/-- Left mouth, in chart s. This choice fixes a lift of the leg. -/
def Leg.lo (b : Ann K) : Leg → K
  | .right => -b.offR
  | .north => b.offR
  | .left => K.pi - b.offL
  | .south => K.pi + b.offL

/-- Right mouth. -/
def Leg.hi (b : Ann K) : Leg → K
  | .right => b.offR
  | .north => K.pi - b.offL
  | .left => K.pi + b.offL
  | .south => 2*K.pi - b.offR

/-- A leg and position (in pocket coordinates). -/
structure View where
  leg : Leg
  q : KV 4

abbrev View.x (v : View) := v.q 2
abbrev View.Y (v : View) := v.q 3

/-- Position in stationary Cartesian coordinates. -/
def View.cart (b : Ann K) (v : View) : KV 4 :=
  b.pocketChart v.q

/-- Signed clearance from mouths (high inside). -/
def View.margin (b : Ann K) (v : View) : K :=
  min (v.Y - b.a * v.leg.lo b) (b.a * v.leg.hi b - v.Y)

/-- Travel the stationary glider to a prescribed Y coordinate.
In Gaussian coordinates (at the pitch in question), this is just a
translation; the last two resulting pocket coordinates are written
explicitly to make invariance of x manifest. -/
def View.bend (b : Ann K) (v : View) (y : K) : View :=
  let p := b.atDepth v.x
  let z := b.ungauss p (b.pocket v.q)
  let z' := z + ((y - v.Y) / b.a) • b.drift p
  let q := b.unpocket (b.gauss p z')
  ⟨v.leg, ![q 0, q 1, v.x, y]⟩

variable [Request] [Design] [Block]

/-- Gap from mouth center. -/
def gap (h : Hall K) : K := h.d ^ s 611

/-- Maximum depth. -/
def tip (h : Hall K) : K := h.d ^ s 612

/-- Region of view coordinates we'll use. -/
def View.Good (h : Hall K) (v : View) : Prop :=
  |v.x| ≤ 2 * tip h ∧ 0.8 * gap h ≤ v.margin h.ann

/-- Allowed motion along the glider toward a hinge (including a
small neighborhood of the hinge). -/
def View.aft (h : Hall K) (v : View) : Set K :=
  let z := h.ann.a * v.leg.hinge
  Set.Icc (min v.Y (z - gap h)) (max v.Y (z + gap h))

/-! ## Scores -/

variable (h : Hall K) (w : D.Dial K)

/-- The depth part of the score. -/
def depth (x : K) : K :=
  min (1000 * (x/w.a - 1)) ((tip h - x)/w.Δ - 50)

/-- Full contribution to the through-score. -/
def View.score (v : View) : K :=
  max (-20) (min 20 (min (depth h w v.x) ((v.margin h.ann - gap h)/w.Δ)))

/-- Gap to the mouth after shortening. -/
def gapAt (x : K) : K :=
  let t := K.smoothTransition (20 * (x / w.Hdiam - 0.25))
  t * gap h + (1-t) * w.edge h.ann 435

/-- Effective angular clearance (high inside). -/
def View.clear (v : View) : K :=
  (v.margin h.ann - gapAt h w v.x)/w.Δ

/-- The abridged crops only use bands centered at depths above a cutoff. -/
def limit : Crop → K
  | .full => 0
  | .lite => 1e-11 * w.W
  | .lower => (h.d ^ s 630)/10

/-! ## Exposure

The A contribution comes with a *viewer*. It handles score,
shortening, and movements directly on views. The occurrence rules
concern core coordinates (not the very slight perturbations to reach a
patch). All crops of one snapshot share one viewer.
-/

/-- Change of positions, from stationary to actual. -/
structure Viewer where
  map : K4 → K4

def Viewer.pos (f : Viewer) (v : View) : K4 :=
  f.map (v.cart h.ann)

/-- Basic rules for a viewer, including the score contribution it reads. -/
structure Viewer.Focus (f : Viewer) (value : K4 → K) : Prop where
  bij : Function.Bijective f.map
  lifts : LiftsOn f.map Set.univ
  hol (p) : HolAt f.map p
  lip (p q) {e : K} : (∀ i, |q i - p i| ≤ e) →
    ∀ i, |(f.map q - q) i - (f.map p - p) i| ≤ h.d ^ s 630 * e
  dif (p) {z : K4} : (∀ i, |z i| ≤ 1) →
    ∀ i, |(difZ f.map p z - z) i| ≤ h.d ^ s 630
  near {p} : |h.level p| ≤ 1000 * w.Hdiam → f.map p = p
  far {p} : 3 * tip h ≤ |h.level p| → f.map p = p
  shift (p i) : |(f.map p - p) i| ≤ h.d ^ s 626 * |h.level p|
  level (p) : |h.level (f.map p) - h.level p| ≤ h.d ^ s 626 * |h.level p|
  score {v} : v.Good h → value (f.pos h v) = v.score h w
  find {p} : value p ≠ -20 → ∃ v, v.Good h ∧ f.pos h v = p

namespace Viewer
open DSL

/-- Placement of active rulings in view. `run` includes the formula
for Y (hinge intercept and signed speed); `retard` simply tracks
any permitted ancestor. -/
structure Mounted (f : Viewer) (r : Wing K) (e : Bool) (a : Coord K) (v : View) : Prop where
  /-- Whole line. -/
  run : ∃ c ∈ Set.Icc (0.9 : K) 1.1, ∀ t,
    0 < r.chart.light (a.1, t) →
    let y := h.ann.a * (v.leg.hinge + Wing.sign e * c * t)
    (t = a.2 → v.Y = y) ∧
    (v.bend h.ann y).Good h ∧
    f.pos h (v.bend h.ann y) = r.chart.pos (a.1, t)
  retard {t} : 0 < r.chart.light (a.1, t) →
    ((a.2 ≤ t ∧ 0 < r.warp.plus (r.warp.bend (a.1, t))) ∨
     (t ≤ a.2 ∧ 0 < r.warp.minus (r.warp.bend (a.1, t)))) →
    ∃ y ∈ v.aft h, (v.bend h.ann y).Good h ∧
      f.pos h (v.bend h.ann y) = r.chart.pos (a.1, t)
  /-- Light is shortened; with positive shine, canvas can depart from
  one only at a (possibly shortened) mouth. -/
  clear : -3 ≤ v.clear h w
  canvas : 0 < r.shine a.1 → 0 ≤ v.clear h w → r.canvas a = 1
  /-- Active bands are cut out in x alone. -/
  band : 0 < r.shine a.1 →
    ∀ {u}, u.Good h → u.leg = v.leg → u.x = v.x → 0 ≤ u.clear h w →
    ∃ c : Coord K, r.chart.pos c = f.pos h u ∧
      r.shine c.1 = r.shine a.1 ∧ r.canvas c = 1

/-- Room even for exposures in the sail, a bit beyond the full arc. -/
structure Envelope (k : Crop) (v : View) : Prop where
  good : v.Good h
  depth : -4.1 ≤ Fly.depth h w v.x
  floor : 0.99 * limit h w k ≤ v.x
  margin : gap h - 9 * w.Δ ≤ v.margin h.ann

/-- View-coordinate description of the wings and coverage throughout
a collection of staves. -/
structure Shows (f : Viewer) (k : Crop) (stock : Set (Stave K)) : Prop where
  place {p} : p ∈ stock → ∀ {e a}, 0 < (p.wing e).chart.light a →
    ∃ v, v.Good h ∧ f.pos h v = (p.wing e).chart.pos a
  lamp {p} : p ∈ stock → ∀ {e a v}, 0 < (p.wing e).chart.light a →
    v.Good h → f.pos h v = (p.wing e).chart.pos a →
    Envelope h w k v ∧ Mounted h w f (p.wing e) e a v
  sail {p} : p ∈ stock → ∀ {z}, 0 < p.sail.flag z →
    ∃ v, Envelope h w k v ∧ f.pos h v = z
  cover {v} : v.Good h → -3 ≤ depth h w v.x → 2 * limit h w k ≤ v.x →
    0 ≤ v.clear h w →
    ∃ p ∈ stock, ∃ e a, (p.wing e).chart.pos a = f.pos h v ∧
      (p.wing e).shine a.1 = 1 ∧ (p.wing e).canvas a = 1

end Viewer

/-! ## Sharp probes

Besides small isotropic probes there will be probes that can move
rather freely in some directions. Here are tests on probes, to
enable sharper estimates. They are in the observer's frame: thus if
we work in rotating coordinates depending on spectators, `g t` is
the nominal metric *already* expressed in those coordinates.
-/

/-- Sites where markers aren't needed. With the short marker
(`broad = false`) this includes deep inside a shortened pocket. -/
def Dismiss (broad : Bool) (z : K4) : Prop :=
  h.level z ≤ 0.95 * w.a ∨
  2 * tip h ≤ h.level z ∨
  (broad = false ∧ |h.level z| ≤ 0.20 * w.Hdiam ∧ w.Admit h.ann 450 z)

/-- Criteria for a probe for a single annual plate.
`z t` is the Cartesian point.
* Off the exposures;
* stationary in the relevant data; or
* in the quiet cylinder, moving according to an arc in pocket
  coordinates with good relative depth precision. -/
def Gentle (broad : Bool) (fee : ℝ) (z : K → K4)
    (g : K → K4 → KMat 4 4) : Prop :=
  (∀ t ∈ delta, Dismiss h w broad (z t)) ∨
  (∀ t ∈ delta, z t = z 0 ∧ g t = g 0) ∨
  ∃ q : K → K4, Arc q ∧ ∃ r : K, 0 < r ∧ ∀ t ∈ delta,
    q t ∈ h.ann.pocketBand ∧
    h.ann.pocketChart (q t) = z t ∧
    2 * |q t 2| ≤ r ∧
    High fee (q t - q 0) ∧
    High fee ((q t 2 - q 0 2) / max |q 0 2| w.a) ∧
    ∀ p, |h.level p| ≤ r → g t p = h.ann.gCart p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
