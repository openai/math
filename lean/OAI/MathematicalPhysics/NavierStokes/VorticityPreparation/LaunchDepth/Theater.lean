module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Visit
public import OAI.Analysis.AsymptoticField.Hyperfinite.NestedSchedules
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SpoolDefinition
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List

/-!
# The tail theater

The construction of winding and synthesis schedules, equipped with their
material evaluator (the reader). This is what one fixes before using
peeling and doing comparisons with actual launch data. For these knots
we have:

* modest command and ambient costs even on the full deep launch path;
* full-disc states, and evaluation used at two clock speeds,
  the very small one for analytic peeling and aliasing;
* virtual launches: a whole skein of comparisons in label coordinates.
  The labels during a comparison do not change with depth. Neighbor
  comparisons are related by a change of labels.

Think of a fixed theater as available at a variety
of base scales and evaluation bandwidths, and also subject to longitude
twist (especially at the outermost comparison). See `Spool` for
traversal on actual data and `Footage` for physical playback.

Theater here includes much of what we want towards Paper II.
Later parts may require also retaining *how* it was constructed.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Playback deck

We use Twin geometry and a synthesized pulse playing a Single.
This deck is fundamentally what we need to build motions, and
to compute the label charts used in calculating the self-interaction.

The player takes two basic parameters:

* `r`, scale of the base room (positive, sharp norm 1),
* `δ`, root twist (in turns; rotation by `-δ`).

A `Spot` is addressed in absolute angles as seen relative to the rotation.
We describe the prescribed ambient map and command, and the physical
configuration of the two spools modulo a rotation.

The flexibility of a twist at the very base allows an application of
symmetry of a whole endpoint signature with respect to all chunks
(independent of angle). Deeper playback between the comparison nodes
will have `δ = 0`.
-/

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Asymptotic.Hyper

variable [Scale]

structure Deck where
  twin : Twin
  pulse : Play
  width : ℝ

namespace Deck
variable (D : Deck)

abbrev s := D.twin.s

def backdrop : Backdrop where
  ψ b t p := D.pulse.f t (room b p)
  width := D.width

def anchor (r δ : 𝓡) (l : Hyper (List Ang)) :=
  rehearse r (-δ) (D.twin.ambient l)

def inv (r δ : 𝓡) (l : Hyper (List Ang)) :=
  rehearse r (-δ) (D.twin.ambient l).symm

def eta (δ : 𝓡) (s : Excursion.HSpot) : 𝓡 := -δ + D.s.tilt s.anc s.angle

def size (r : 𝓡) (s : Excursion.HSpot) : 𝓡 := r * D.s.size s.depth

open Classical in
/-- Play upwards or downwards according to the traversal orientation. -/
def edge (r δ : 𝓡) (s : Excursion.HSpot) : Play :=
  let down := D.pulse.conj (.proper (D.eta δ s)) (D.size r s)
  if s.down = .std true then down else down.inTime 1 (-1)

/-- Played from root coordinates. -/
def play (r δ : 𝓡) (s : Excursion.HSpot) : Play :=
  (D.edge r δ s).pre (D.anchor r δ s.anc) (D.inv r δ s.anc)

/-- Physical configuration, stripped of the rotation `eta`. -/
def Y (r δ : 𝓡) (s : Excursion.HSpot) (t : 𝓡) (b : Bool)
    (p : AsymptoticVector3) : AsymptoticVector3 :=
  D.backdrop.Y D.s r s.anc (Asymptotic.Hyper.colAng s.angle)
    (Excursion.Screen.time s t) b (shift δ p)

structure Law (W ε : ℝ) : Prop where
  twin : ∃ r, D.twin.Law r
  pulse : D.pulse.Pulse W ε D.width (D.twin.move.f 1)

/-- Chart identification and behavior under adding a fixed trunk to the tree. -/
structure Alignment : Prop where
  backdrop : D.backdrop.Good
  anchor_nil {r} : ‖r‖ = 1 → ∀ δ, D.anchor r δ .nil = id
  eq {r} (hr : ‖r‖ = 1) (δ) {s} (hs : D.s.fits (Hyper.depth s))
    (t b) {p} (hp : p ∈ strip 1) :
    (D.play r δ s).f t (r • room b p) =
      O2.rotate (D.eta δ s) (D.Y r δ s t b p)
  play_prepend {r} (hr : ‖r‖ = 1) {s} (hs : D.s.fits (Hyper.depth s))
    {l} (hl : D.s.fits (Hyper.length l)) (hoff : D.s.off l = 0) :
    D.play r 0 (s.prepend l) = (D.play (r * D.s.size l.length) 0 s).pre
      (D.anchor r 0 l) (D.inv r 0 l)
  Y_prepend (r) {s} (hs : D.s.fits (Hyper.depth s))
    {l} (hl : D.s.fits (Hyper.length l)) (t b p) :
    D.Y r 0 (s.prepend l) t b p =
      D.Y (r * D.s.size l.length) 0 s t b (D.s.fold l p)

/-- Geometry (ambient bounds) and exactness of playing one elementary
step on the deck. Includes conjugacy under change of initial longitude. -/
structure Playback (W ε : ℝ) (r : 𝓡) : Prop where
  good (δ) {s : Excursion.HSpot} : D.s.fits s.depth →
    (D.play r δ s).Good W ε D.width ‖D.s.len s.depth‖⁻¹ univ
  before (δ) {s : Excursion.HSpot} : D.s.fits s.depth → ∀ {t}, t ≤ 1 / 3 →
    (D.play r δ s).Rest t (D.anchor r δ s.src)
  after (δ) {s : Excursion.HSpot} : D.s.fits s.depth → ∀ {t}, 2 / 3 ≤ t →
    (D.play r δ s).Rest t (D.anchor r δ s.dst)
  family : Play.Family (fun p : 𝓡 × Excursion.HSpot => D.play r p.1 p.2)
    ({p | D.s.fits p.2.depth} ×ˢ univ)
  conj (δ) {s : Excursion.HSpot} : D.s.fits s.depth →
    D.play r δ s = (D.play r 0 s).conj (.proper (-δ))

/-! ## Replay of schedules

At any position the nominal map (as a map from root coordinates)
is identified with that of the individual traversal at the corresponding stage,
even for extremely long schedules, and has the same quantitative guarantees.
Schedules can be joined up, and can be replayed further down the tree.
-/

def part (r δ : 𝓡) (U : Excursion.Schedule Excursion.Spot) (i : Hyper ℕ) : Play :=
  (D.play r δ (U.get i).atom).inTime (- (U.runs.t i) / U.runs.dur i) (U.runs.dur i)⁻¹

def replay (r δ : 𝓡) (U : Excursion.Schedule Excursion.Spot) : Play :=
  Play.splice U.runs (D.part r δ U)

structure Can (r : 𝓡) (U : Excursion.Schedule Excursion.Spot) (p : ℝ) (H : Hyper ℕ)
    (a b : Hyper (List Ang)) : Prop where
  norm : ‖r‖ = 1
  fits : D.s.fits H
  upper : U.UpperDepth H
  trace : U.Trace a b
  performs : U.Performs p

/-- Guarantees on a replayable path. Uniform family (NI) under twisting, exact formula
on each row, resting on collars. -/
structure Replays (W ε : ℝ) (r : 𝓡) (U : Excursion.Schedule Excursion.Spot) (p : ℝ)
    (H : Hyper ℕ) (a b : Hyper (List Ang)) : Prop where
  good (δ) : (D.replay r δ U).Good W ε (p * D.width) ‖D.s.len H‖⁻¹ univ
  family : Play.Family (fun δ => D.replay r δ U) univ
  same (δ) {i} (hi : i < U.length) {t} (ht : t ∈ thicken p (U.runs.row i)) :
    (D.replay r δ U).Same (D.part r δ U i) t
  before (δ) {t} (ht : t ∈ thicken p (Iic 0)) : (D.replay r δ U).Rest t (D.anchor r δ a)
  after (δ) {t} (ht : t ∈ thicken p (Ici U.time)) : (D.replay r δ U).Rest t (D.anchor r δ b)

structure ReplayLaw (W ε : ℝ) : Prop where
  replays {r U p H a b} : D.Can r U p H a b → D.Replays W ε r U p H a b

  twist {r U p H a b} (h : D.Can r U p H a b) (δ) :
    D.replay r δ U = (D.replay r 0 U).conj (.proper (-δ))
  prepend {r U p H a b} (h : D.Can r U p H a b) {l}
    (hl : D.s.fits (Hyper.length l)) (hoff : D.s.off l = 0) :
    D.replay r 0 (U.prependAll l) = (D.replay (r * D.s.size l.length) 0 U).pre
      (D.anchor r 0 l) (D.inv r 0 l)
  left {r U V p H a b c} (hU : D.Can r U p H a b) (hV : D.Can r V p H b c)
    (δ) {t} (ht : t ∈ thicken p (Icc 0 U.time)) :
    (D.replay r δ (U ++ V)).Same (D.replay r δ U) t
  right {r U V p H a b c} (hU : D.Can r U p H a b) (hV : D.Can r V p H b c)
    (δ) {t} (ht : t ∈ thicken p (Icc 0 V.time)) :
    ((D.replay r δ (U ++ V)).inTime U.time 1).Same (D.replay r δ V) t

end Deck

namespace Deck
variable {D : Deck} {W ε : ℝ} {r : 𝓡} {U : Excursion.Schedule Excursion.Spot} {p : ℝ}
  {H : Hyper ℕ} {a b : Hyper (List Ang)} (hr : D.Replays W ε r U p H a b)

lemma Can.depth (h : D.Can r U p H a b) {i} (hi : i < U.length) : (U.get i).atom.depth < H :=
  Hyper.upperDepth_iff.mp h.upper _ (Hyper.get_mem hi)

lemma phase_expr (T : Timeline) (i t) :
    T.phase i t = - T.t i / T.dur i + (T.dur i)⁻¹ * t := by
  rw [Timeline.phase, sub_div, neg_div, div_eq_mul_inv, mul_comm t, sub_eq_add_neg, add_comm]

include hr

lemma Replays.f (δ) {i} (hi : i < U.length) {t} (ht : t ∈ thicken p (U.runs.row i)) :
    (D.replay r δ U).f t = (D.play r δ (U.get i).atom).f (U.runs.phase i t) := by
  rw [phase_expr]
  exact (hr.same δ hi ht).1

lemma Replays.cmd (δ) {i} (hi : i < U.length) {t} (ht : t ∈ thicken p (U.runs.row i)) :
    (D.replay r δ U).cmd t =
      (U.runs.dur i)⁻¹ • (D.play r δ (U.get i).atom).cmd (U.runs.phase i t) := by
  rw [phase_expr]
  exact (hr.same δ hi ht).2.2

end Deck

/-! ## Theater: material evaluation -/

/-- Geometry, schedule system, nonlinear evaluator. -/
structure Theater where
  D : Deck
  L : Excursion.Loom
  scene : 𝓡 → 𝓡 → Excursion.HSpot → 𝓡 → Scene

namespace Theater

variable (T : Theater)

def reader (r δ : 𝓡) : Reader Excursion.Spot where
  allowed := T.L.d.allowed
  scene := T.scene r δ

lemma tape_scene (r δ) {p} {U : Excursion.Schedule Excursion.Spot} (hp : U.Performs p) {i}
    (hi : i < U.length) (t) :
    ((T.reader r δ).tape U).scene (i, t) = T.scene r δ (U.get i).atom t := by
  change T.scene _ _ _ (Reader.evtTime _ _) = _
  rw [Reader.evtTime, ite_eq_right (hp.keeps _ (Hyper.get_mem hi)).pos.asymm]

def pass : Pass := ⟨T.D.s, T.L.stem 1⟩

/-- Scale at a node when the root scale is `r`. -/
def base (r : 𝓡) (i : ℕ) := r * T.D.s.size (T.L.steps (T.L.passes - i))

def skein (r : 𝓡) : Skein where
  top := T.L.passes
  page i :=
    ⟨T.reader (T.base r i) 0, T.L.short i, T.L.graft (i - 1), T.L.join (i - 1)⟩
  pass := T.pass

/-- Conditions on a bandwidth ladder. -/
structure Ladder (e : ℕ → EvalParams) : Prop where
  room {i} : i ≤ T.L.passes → T.L.turns ^ 3 ≤ (e i).L
  L {i} : i < T.L.passes → (e i).L = (e (i + 1)).L
  R {i} : i < T.L.passes → (e i).R = (e (i + 1)).R * T.pass.factor

/-- Rules guaranteed for the reader, at any positive sharp-unit base scale
and evaluation bandwidth fitting the local comparison geometry.
`aliasing` is on tiny clocks; under small-curl hypotheses
it will continue analytically to larger clocks. -/
structure Reads (r : 𝓡) (e : EvalParams) : Prop where
  safe (δ) : (T.reader r δ).Safe e true
  ni : Reader.NIFam e (T.reader r) univ
  realizes (δ) {s} (hs : T.L.d.allowed s) {t} (ht : t ∈ collar) :
    (T.scene r δ s t).Realizes e (T.D.Y r δ s t)
  plot (δ) {s} (hs : T.L.d.allowed s) {t} (ht : t ∈ collar) {d}
    (hd : ‖d‖ ≤ T.D.width) :
    Scene.Plot e (fun z => T.scene r δ s (t + z * d))
  aliasing {U} (h : T.L.d.Fits U) (hs : T.L.d.w.Sym U)
    {F : Force} (hF : F.OK e) {w : State} (hw : w.OK e)
    (δ) {u : 𝓡} (hu : ‖u‖ < 1) :
    ((T.reader r δ).tape U).finish e F w (e.clock * u) =
      ((T.reader r 0).tape U).finish e F w (e.clock * u)

/-- Playback and schedule certificates. -/
structure Frame (W ε : ℝ) : Prop where
  deck : T.D.Law W ε
  loom : T.L.Valid T.D.s.α T.D.s.σ
  replay : T.D.ReplayLaw W ε
  alignment : T.D.Alignment
  laws : T.L.Laws
  m : T.L.d.w.m = T.D.s.m

/-- Also: reader aliasing and skein law (correction across depths on good launches). -/
structure Law (W ε : ℝ) : Prop extends T.Frame W ε where
  reads {r : 𝓡} (p : 0 < r) (n : ‖r‖ = 1) {e : EvalParams}
    (hl : T.L.turns ^ 3 ≤ e.L) :
    T.Reads r e
  skein {r : 𝓡} (p : 0 < r) (n : ‖r‖ = 1) {e} (he : T.Ladder e) :
    (T.skein r).OK e

end Theater


/-- A winding launch. -/
structure Track where
  theater : Theater
  /-- Root spatial scale. -/
  r : 𝓡
  /-- Duration unit. -/
  β : 𝓡
  launch : 𝓡

namespace Track

variable (c : Track)

abbrev D := c.theater.D
abbrev L := c.theater.L
abbrev m := c.L.passes

def date (t : 𝓡) := c.launch + c.β * t

def gate (i : ℕ) := c.date (c.L.deep i).time

def start (i : ℕ) := c.gate i - c.β * (c.L.short i).time

def base (i : ℕ) := c.theater.base c.r i

def anchor (i : ℕ) := c.D.anchor c.r 0 (c.L.stem (c.m - i))

def inv (i : ℕ) := c.D.inv c.r 0 (c.L.stem (c.m - i))

def step (i : ℕ) := c.D.anchor (c.base (i + 1)) 0 (c.L.stem 1)

def delay (a : 𝓡) (P : Play) := P.inTime (-a / c.β) c.β⁻¹

/-- From deepest launch through last gate, in root label coordinates:
fix a label in the workspace and the placement throughout solves the
pure command ODE. -/
def whole := c.delay c.launch (c.D.replay c.r 0 (c.L.deep c.m))

def short (i : ℕ) := c.delay (c.start i) (c.D.replay (c.base i) 0 (c.L.short i))

def join (i : ℕ) := c.delay (c.gate i) (c.D.replay (c.base (i + 1)) 0 (c.L.join i))

def turns (i : ℕ) := c.L.turns ^ (c.m - i)

def pause := ‖c.β‖ * c.L.tick

def width := c.pause * c.D.width

/-- Hypotheses for track laws; only geometry/costs matter here. In particular
we do not require aliasing or peeling output on any launch data. -/
structure Setup (W ε : ℝ) : Prop where
  frame : c.theater.Frame W ε
  pos_r : 0 < c.r
  norm_r : ‖c.r‖ = 1
  pos_β : 0 < c.β
  norm_β : ‖c.β‖ ≤ 1

/-- The long path spanning a pair. -/
def pairPlay (i : ℕ) :=
  c.delay (c.start i) (c.D.replay (c.base (i + 1)) 0 (c.L.long i))

structure PairLaws (W ε : ℝ) : Prop where
  long {i} : i < c.m → (c.L.long i).Performs c.L.tick
  long_gate {i} : i < c.m → c.gate (i + 1) = c.start i + c.β * (c.L.long i).time
  pair_good {i} : i < c.m → (c.pairPlay i).Good W ε c.width (c.L.turns ^ 3)⁻¹ univ
  pair_left {i t} : i < c.m → t ∈ thicken c.pause (Icc (c.start i) (c.gate i)) →
    ((c.pairPlay i).pre (c.anchor (i + 1)) (c.inv (i + 1))).Same
      ((c.short i).pre (c.anchor i) (c.inv i)) t
  pair_right {i t} : i < c.m → t ∈ thicken c.pause (Icc (c.gate i) (c.gate (i + 1))) →
    (c.pairPlay i).Same (c.join i) t

/-- Gates with their pauses, playback at and between gates, and comparison
tracks adjusted to align around these dates. Whole and piece plays all have
uniform costs within their own coordinates, the latter using just the
one-comparison budget. -/
structure Laws (W ε : ℝ) : Prop extends c.PairLaws W ε where
  loom : c.L.Laws
  pause_pos : 0 < c.pause
  pause_le : c.pause ≤ ‖c.β‖
  width_pos : 0 < c.width
  width_le : c.width ≤ c.pause

  start_zero : c.start 0 = c.launch
  start_lt {i} : i ≤ c.m → c.start i < c.gate i
  norm_start {i} : i ≤ c.m → ‖c.gate i - c.start i‖ = ‖c.β‖
  launch_lt {i} : i ≤ c.m → c.launch < c.gate i
  norm_launch {i} : i ≤ c.m → ‖c.gate i - c.launch‖ = ‖c.β‖
  gate_lt {i j} : i < j → j ≤ c.m → c.gate i < c.gate j
  norm_gate {i j} : i < j → j ≤ c.m → ‖c.gate j - c.gate i‖ = ‖c.β‖

  gate_succ {i} : i < c.m →
    c.gate (i + 1) = c.gate i + c.β * (c.L.join i).time

  base_m : c.base c.m = c.r
  base_pos (i) : 0 < c.base i
  base_norm (i) : ‖c.base i‖ = 1
  base_step {i} : i < c.m → c.base i = c.base (i + 1) * c.D.s.size c.L.span
  fits_steps (i) : c.D.s.fits (c.L.steps i)
  norm_len (i) : ‖c.D.s.len (c.L.steps i)‖ = c.L.turns ^ i
  anchor_m : c.anchor c.m = id
  anchor_step {i} : i < c.m → c.anchor i = c.step i ∘ c.anchor (i + 1)
  left (i) : Function.LeftInverse (c.inv i) (c.anchor i)
  right (i) : Function.RightInverse (c.inv i) (c.anchor i)
  exterior (i) {x} : 1 < ‖x‖ → c.anchor i x = x

  whole : c.whole.Good W ε c.width (c.turns 0 * c.L.turns ^ 3)⁻¹ univ
  before {t} : t ∈ thicken c.pause (Iic c.launch) → c.whole.Rest t (c.anchor 0)
  after {t} : t ∈ thicken c.pause (Ici (c.gate c.m)) → c.whole.Rest t id
  at_gate {i} : i ≤ c.m → ∀ {t}, ‖t - c.gate i‖ < c.pause →
    c.whole.Rest t (c.anchor i)

  short {i} : i ≤ c.m → (c.short i).Good W ε c.width (c.L.turns ^ 3)⁻¹ univ
  short_before {i t} : i ≤ c.m → t ∈ thicken c.pause (Iic (c.start i)) →
    (c.short i).Rest t id
  short_after {i t} : i ≤ c.m → t ∈ thicken c.pause (Ici (c.gate i)) →
    (c.short i).Rest t id

  join {i} : i < c.m → (c.join i).Good W ε c.width (c.L.turns ^ 3)⁻¹ univ
  join_before {i t} : i < c.m → t ∈ thicken c.pause (Iic (c.gate i)) →
    (c.join i).Rest t (c.step i)
  join_after {i t} : i < c.m → t ∈ thicken c.pause (Ici (c.gate (i + 1))) →
    (c.join i).Rest t id

  same_short {t} : t ∈ thicken c.pause (Icc c.launch (c.gate 0)) →
    c.whole.Same ((c.short 0).pre (c.anchor 0) (c.inv 0)) t
  same_join {i t} : i < c.m →
    t ∈ thicken c.pause (Icc (c.gate i) (c.gate (i + 1))) →
    c.whole.Same ((c.join i).pre (c.anchor (i + 1)) (c.inv (i + 1))) t

end Track
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
