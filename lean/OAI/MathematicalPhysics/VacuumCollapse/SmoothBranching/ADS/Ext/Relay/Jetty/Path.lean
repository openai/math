module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals

/-!
# Paths on folds

To split a divergence source with each individual actuator responsible
for its own divergence constraint, we use the geometry of overlaps
(ADS breact, *Divergence on an overlap*; rgeo,
*Paths for splitting the divergence*). The geometric task here is to
produce two tiers of covers with controlled overlap paths, on a band of
scores.

This file gives conditions on paths and on marker systems
for making such covers. No smoothness is required: lifting markers
and trails suffice (smoothing can be deferred). No regular dependence of
the paths on the starting point is needed.

* `Receipt`: availability of the covers.
* `Cruise`: a route with controlled speed and brief passage
  through the high-curvature region.
* `Visa`: criteria using orbits and pairwise priority within
  one spectator slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Canals

variable [Zoom]

/-- Spectator times spacetime. -/
abbrev Node := K × KV 4

/-- Lifting and invariant. -/
structure Marker (R : Node → Node → Prop) (f : Node → K) : Prop where
  lifts : Lifts f
  fixed {x y : Node} : R x y → f y = f x

section Covers

variable {ι : Type}

/-- Covering by badges with supporting aprons refined to lie
in `target`. On a pairwise overlap, we can travel to a stop
using that pair's aprons. -/
structure Openings (R : Node → Node → Prop) (a : ℝ) (h : K) (stop : Set Node)
    (demand : Set Node) (target : ι → Set Node) (b e : ι → Node → K) : Prop where
  badge (i : ι) : Marker R (b i)
  apron (i : ι) : Marker R (e i)
  thru (i : ι) (x : Node) : 0.5 ≤ e i x → x ∈ target i
  pair (i : ι) (x : Node) : 0.5 ≤ b i x → 0.8 ≤ e i x
  cover (x : Node) : x ∈ demand → ∃ i, ∀ y ∈ disc a x, 0.8 ≤ b i y
  paths (i j : ι) (x : Node) : i ≠ j → x ∈ demand → 0.5 ≤ b i x → 0.5 ≤ b j x →
    ∃ z : KV 4, (∀ y ∈ disc a (x.1, z), y ∈ stop) ∧
      Trail h {u | ∀ y ∈ disc a (x.1, u), 0.8 ≤ e i y ∧ 0.8 ≤ e j y} x.2 z 1e5

/-- Cover; refine each member to a cover. -/
def Trellis (R : Node → Node → Prop) (a : ℝ) (h : K) (stop : Set Node)
    (demand : Set Node) (target : ι → Set Node) : Prop :=
  ∃ s : Finset ℕ, ∃ d : ↑s → Set Node,
    (∃ b e, Openings R a h stop demand d b e) ∧
    ∀ i, ∃ b e, Openings R a h stop (d i) target b e

/-- A through launch: sufficient shine and canvas, and the canvas
continues to stay in `V` on the whole ruling. -/
def Span (w : Wing K) (V : Set (KV 4)) (x : KV 4) : Prop :=
  ∃ p, w.chart.pos p = x ∧ 0.98 ≤ w.shine p.1 ∧ 0.9 ≤ w.canvas p ∧
    ∀ t, 0.05 ≤ w.canvas (p.1, t) → w.chart.pos (p.1, t) ∈ V

open D.Geo in
/-- For a system of admissible pens (one wing at a time), two-tier covers
on a score band, with latitude to initialize at arbitrary demand,
refine onto an arbitrary index set, and land in arbitrary target and stop
sets subject only to the stated bounds. -/
def Receipt (R : Node → Node → Prop) (a : ℝ) (h : K)
    {P : Type} (adm : P → Prop) (wing : P → K → Wing K)
    (prior full : Node → K) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v < 1 →
    ∀ {I : Type} (label : I → P), (∀ p, adm p → ∃ i, label i = p) →
      ∀ (demand : Set Node) (target : I → Set Node) (stop : Set Node),
        (∀ x ∈ demand, AtLeast (full x) v ∧ ¬ AtLeast (prior x) v) →
        (∀ i x, adm (label i) →
          Span (wing (label i) x.1) {z | AtLeast (full (x.1, z)) u} x.2 →
          x ∈ target i) →
        (∀ x, 2 ≤ prior x → x ∈ stop) →
        Trellis R a h stop demand target

end Covers

/-- Brief hot passage, allowing two visits. -/
def Brief (h : K) (f : K → KV 4) (L : K) (I : Set K) : Prop :=
  ∃ c, ∀ t ∈ I, ∀ s ∈ I, t ≤ s →
    (s ≤ c ∨ c ≤ t) → Hot h (f t) → Hot h (f s) →
    L * (s - t) ≤ 1000 * K.sqrt (K.sqrt h)

/-- A route on a closed interval, with controlled speed
and brief hot passage. -/
def Cruise (h : K) (f : K → KV 4) (a b : K) : Prop :=
  LiftsOn f (Set.Icc a b) ∧
    ∃ L : K, 0 < L ∧ L * (b - a) ≤ 10000 ∧
      (∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
        Cart.size (f t - f s) ≤ L * |t - s|) ∧
      Brief h f L (Set.Icc a b)

section Orbit

/-- From any contact point from `s` toward `e`, rise immediately moving on. -/
def Inclines (live : K → Prop) (g : K → K) (c s e : K) : Prop :=
  ∀ t ∈ Set.uIcc s e, live t → g t = c →
    ∀ u ∈ Set.uIcc t e, u ≠ t → ∃ v ∈ Set.uIcc t u, c < g v

/-- Condition within one rank, spectator frozen. There are two overlapping
label systems, `slots` (natural indices ordered by priority, smaller first)
and pens of type `P`, each slot using some pens (`uses`). Given:

* Retired region, complement of the live region; here low-rank routes
  already take over.
* Score `value` from each slot, and an inner score (`apron`) to be used
  to trigger badges.
* On pens, gates. At an active gate we expect the pen to pass fully through.
  Abstract this by `spans` (to be `Span` for the assembled pen or equivalent).

We ask for orbits on which slot and gates are maintained and which exit on
both sides. A pairwise condition is the key to paths for overlaps. Suppose
two different slots are present (apron high), with the one of higher priority
slightly weaker than the other by score. Travel along its orbit. Then, in
one of the two directions, the second can't weaken below the given score. -/
structure Visa {P : Type} (h : K)
    (slots : Finset ℕ) (uses : ℕ → P → Prop) (retired : Set (KV 4))
    (value apron : ℕ → KV 4 → K)
    (gate : P → KV 4 → K) (spans : P → Set (KV 4) → KV 4 → Prop) : Prop where
  cover {i x} : i ∈ slots → x ∉ retired → 0 ≤ value i x →
    ∃ j ∈ slots, min 2 (value i x) ≤ apron j x
  gate_cover {i x} : i ∈ slots → x ∉ retired → 0 ≤ apron i x →
    ∃ p, uses i p ∧ 1 ≤ gate p x
  span {i x p} : i ∈ slots → uses i p → x ∉ retired →
    0 ≤ apron i x → 0 < gate p x →
    spans p {y | y ∉ retired → min 2 (apron i x) ≤ value i y} x
  orbit {i x} : i ∈ slots → x ∉ retired → 0 ≤ apron i x →
    ∃ f a b s, s ∈ Set.Icc a b ∧ f s = x ∧ Cruise h f a b ∧
      f a ∈ retired ∧ f b ∈ retired ∧
      (∀ t ∈ Set.Icc a b, f t ∉ retired →
        min 2 (apron i x) ≤ apron i (f t) ∧
        ∀ p, uses i p → 0 < gate p x → min 1 (gate p x) ≤ gate p (f t)) ∧
      (apron i x ≤ 2 → (∀ j ∈ slots, j < i → apron j x ≤ 2) →
        ∀ j ∈ slots, i < j → apron i x < apron j x →
          let live := fun t => f t ∉ retired
          let g := fun t => apron j (f t)
          Inclines live g (apron i x) s a ∨ Inclines live g (apron i x) s b)

end Orbit

/-! ## Stability -/

open D.Geo in
/-- Disc stability needed of the score and gate markers. -/
structure Durable (R : Node → Node → Prop) (a : ℝ) (f : Node → K) : Prop
    extends Marker R f where
  stable {t : ℝ} {x y : Node} : t ∈ Set.Icc (0 : ℝ) 8 → y ∈ disc a x →
    AtLeast (f x) t → AtLeast (f y) t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
