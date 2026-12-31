module

public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.ClockNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Layout
import OAI.MathematicalPhysics.NewtonianGravity.PackingNC

/-!
# Physical junctions

## Physical-step interface

We present the contract used between the dynamical study of a single step
(`CycleTheorem`) and the full excursion (`Route`). A step goes between
ordinary binary apocenters. Everything here is in the isolated triple (the
moment and power-budget estimates needed to control perturbations are why
we chop the excursion into such steps).

Side convention: `true` *outbound* (sending); `false` inbound (receiving).
This agrees with the legs theorem and is **opposite** the side boolean on
wings. `Route` is a family of tours for a physical engine, with convergence
of the two endpoint knots at a fixed reference.

The second half of this file uses these notions to specify how
construction, traversal and matching meet.

In this part of the proof we often enable typeclass caches
(`FastNormed`, `FastBox`, `FastCoord` in Common) for performance
on large products.
-/

@[expose] public section
noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Two Final Triple Filter Topology

variable {d : ℕ}

abbrev Input (d : ℕ) := Param × Ports (Center d)

/-- Epoch coordinates for an engine's reduced state. -/
def packed (p : Param) (u : Port d) : Loc d :=
  (p, pcWrite d u)

namespace Engine
variable (e : Engine Param (Center d))

/-- Epoch coordinates at a knot. -/
def loc (b : Bool) (ε : ℝ) (p : Param) (y : Knot (Center d)) : Loc d :=
  packed p (toReduced (e.κ p) (e.c p) b ε y)

/-- Return to knot coordinates. -/
def load (b : Bool) (ε : ℝ) (x : Loc d) : Param × Knot (Center d) :=
  (x.1, toKnot (e.κ x.1) (e.c x.1) b ε (pcRead d x.2))

end Engine

/-- Geographic rays at zero longitude for the limiting configuration. -/
def ray (p : Param) (z : Center d) :=
  Geographic.reduced 0 p.1 z

def apo (p : Param) (z : Center d) :=
  Kepler.apo (Split.B.k p.mass) (-1 / 2) (ray p z).2.2

/-- Limiting data. In particular elliptical, noncircular,
nonrectilinear. The ordering property gives the mass inequality
used to avoid cancellation of moments. -/
structure Profile (p : Param) (z : Center d) : Prop where
  valid : p.Valid
  area : |Center.area d z| < p.1
  ecc : 0 < Kepler.gamma (Split.B.k p.mass) (-1 / 2) (ray p z).2.2
  spin : 0 < ‖(Geographic.stereo z).2‖
  order : Monotone p.mass

/-- Ordinary endpoint in split B at longitude θ. -/
def endpoint (c : EpochCut) (θ : ℝ) (x : Loc d) : Pt d :=
  mapPt (azimuth d θ) (Compact.atCut c x)

/-- Step arguments: `(p, ε, y, θ)`. Here `y` is always the input knot
in positive leg orientation; `θ` is the starting longitude in chronological
orientation. -/
abbrev StepArg (d : ℕ) := Param × ℝ × Knot (Center d) × ℝ

structure Cycle (d : ℕ) where
  e : Engine Param (Center d)
  cut : EpochCut
  /-- read out both chronological states (in remote coordinates)
  and passage duration -/
  chron : Bool → StepArg d → Pt d × Pt d × ℝ
  δ : ℝ
  low : ℝ
  high : ℝ
  phase : ℕ → ℂ →L[ℝ] ℝ
  footprint : Set (Compact.RemoteData d)
  shell : Set (StepArg d)

namespace Cycle
variable (c : Cycle d)

structure StepRecord (M : ℕ) (b : Bool) (p : Param) (ε : ℝ)
    (y : Knot (Center d)) (θ : ℝ) (x x' : Pt d) (t : ℝ) : Prop where
  remote : Compact.RemoteStep c.footprint (ε ^ 2) p.mass x x' t
  mem : (p, ε, y, θ) ∈ c.shell
  chron : c.chron b (p, ε, y, θ) = (shrink (ε ^ 2) x, shrink (ε ^ 2) x', t)
  moment (j : ℕ) (hj : j ∈ Set.Icc 2 M) :
    let f := Compact.stepMoment j p.mass x t
    c.low ≤ (ε ^ 2) ^ j * c.phase j f ∧ (ε ^ 2) ^ j * ‖f‖ ≤ c.high

/-- Physical excursion step: in positive leg orientation in (x, x', T, L), and the
record given in chronological order starting at longitude θ. -/
structure Physical (M : ℕ) (b : Bool) (p : Param) (ε : ℝ)
    (y : Knot (Center d)) (x x' : Loc d) (T L : ℝ) : Prop where
  orbit : OnOrbit c.cut c.cut x x' T L
  time : orient b T ∈ Set.Icc c.low c.high
  record (θ) (hθ : |θ| < c.δ) :
    c.StepRecord M b p ε y θ
      (endpoint c.cut θ (if b then x else x'))
      (endpoint c.cut (θ + orient b L) (if b then x' else x))
      (orient b T)

/-- Cycle setup for moment orders through M. A compact footprint
permits remote passage estimates downstream; shell and chron
allow predicting both endpoint states (and step time) directly. -/
structure Ready (M : ℕ) (p₀ : Param) (z₀ : Center d) : Prop where
  split : c.cut.split = .B
  bracket : apo p₀ z₀ ∈ Set.Ioo c.cut.lo c.cut.hi
  ready : c.e.Ready p₀ z₀
  kappa : c.e.κ p₀ = Split.B.kappa p₀.mass
  pos : 0 < c.δ
  low : 0 < c.low
  high : 0 < c.high
  compact : IsCompact c.footprint
  remote : ∀ x ∈ c.footprint, Compact.RemoteValid x
  shell : IsCompact c.shell
  nc : ∀ b, ∀ x ∈ c.shell, NC.NCAt (c.chron b) x
  physical (b : Bool) {p : Param} {ε : ℝ} {y : Knot (Center d)}
      (hp : dist p p₀ < c.δ) (hε : ε ∈ Set.Ioo 0 c.δ)
      (hy : Good (c.e.c p₀) z₀ c.δ (c.e.c p) y) :
    let S := c.e.step b
    c.Physical M b p ε y
      (c.e.loc b ε p y) (c.e.loc b ε p (S.next p ε y))
      (S.time p ε y) (S.yaw p ε y)

end Cycle

/-- Interface with the physical step proof. -/
def CycleTheorem : Prop :=
  ∀ {d}, d = 2 ∨ d = 3 → ∀ M {p₀} {z₀ : Center d},
    Profile p₀ z₀ → ∃ c : Cycle d, c.Ready M p₀ z₀

/-- Family of mixed excursions supplied by a cycle engine. -/
structure Route (d : ℕ) where
  p : Param
  s : Ports (Center d)
  a : Bool → Knot (Center d)
  J : Bool → ℕ
  c : Cycle d
  tour : ℕ → Tour Param (Center d)

namespace Route
variable (r : Route d)

def center : Input d := (r.p, r.s)

def cut : EpochCut := r.c.cut

def layout (K : ℕ) : Layout := ⟨r.J, K⟩

def ε (b : Bool) : ℝ := dy (r.J b)

def ep (b : Bool) (K : ℕ) (x : Input d) : PC d :=
  (r.c.e.loc b (r.ε b) x.1 ((r.tour K).endpt b x)).2

def endpt (b : Bool) (K : ℕ) (x : Input d) : Loc d := (x.1, r.ep b K x)

def anchor (b : Bool) : Loc d :=
  r.c.e.loc b (r.ε b) r.p (r.a b)

structure Ready (M : ℕ) : Prop where
  ready : r.c.Ready M r.p r.s.2
  small : ∀ b, r.ε b < r.c.δ
  tours : ∃ ρ > 0, ∃ tol, Excursions r.c.e r.p r.s r.c.δ ρ tol r.J r.tour
  good : ∀ b, Good (r.c.e.c r.p) r.s.2 r.c.δ (r.c.e.c r.p) (r.a b)
  converges : ∀ b, Tendsto (fun K => (r.tour K).endpt b r.center) atTop (𝓝 (r.a b))

end Route

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

/-!
## Matching junction

Two more internal interfaces for §Parabolic.

* `AnchorTheorem`: transporting the parabolic match to two (remote,
  fixed-scale) anchor points, constructing a route converging
  pointwise to the match sheet.
* `BridgeTheorem`: traversing a route to obtain the middle of a
  measurement move with estimates and prediction.

They meet in the final matching: implicit solution at the tour
endpoints, finding excursion inputs and narrows for both wings on a fixed
patch.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Two Final Filter Topology

variable {d : ℕ}

/-- Unknowns of the final matching: narrow coordinates (sending,
receiving) and common excursion input. -/
abbrev Unknowns (d : ℕ) := PC d × Ports (Center d)

/-- Two outputs as a pair (using the wing boolean). -/
def both {E : Type} (f : Bool → E) : E × E := (f false, f true)

/-- Continued limiting wing on its plaque. -/
def plaque (P : Plant d) (a : Bool → Atom d) (b : Bool) (x : Rn d) : PC d :=
  (Wing.last P b (a b) (P.p, 0, x)).2

/-- Coordinates on the limiting (parabolic) matching sheet.

`Ports` here is used twice: for parametrizing the sheet, using the two
phases and common limiting center; and for the input to the excursion,
using the two clocks and terminal center. `input` goes from one to
the other. -/
structure Sheet (d : ℕ) where
  param : Ports (Center d)
  input : Ports (Center d) → Ports (Center d)
  ep : Bool → Ports (Center d) → PC d

/-- Limiting mismatch, on the matching sheet. -/
def Sheet.residual (S : Sheet d) (P : Plant d) (a : Bool → Atom d) (w : Unknowns d) :=
  both fun b => plaque P a b (pick b w.1) - S.ep b w.2

/-- Wing conventions on b here. -/
structure Anchored (M : ℕ) (P : Plant d)
    (l : Bool → Option (SyncBranch d)) (u : PC d)
    (a : Bool → Atom d) (X : PC d) (r : Route d) (S : Sheet d) : Prop where
  send : (a false).dst = r.cut
  recv : (a true).src = r.cut
  patch (b) : Wing.Patch P b (l b) (a b) (unscaled b (P.p, u) X)
  route : r.Ready M
  center : (P.p, S.input S.param) = r.center
  smooth : ContDiffAt ℝ 2 S.input S.param
  solution : S.residual P a (X, S.param) = 0
  regular : Match.Regular (S.residual P a) (X, S.param)
  converges : ∀ᶠ s in 𝓝 S.param, ∀ b,
    Tendsto (fun K => r.ep (!b) K (P.p, S.input s)) atTop (𝓝 (S.ep b s))

def AnchorTheorem : Prop :=
  ∀ {d}, d = 2 ∨ d = 3 →
    ∀ (M : ℕ) (P : Plant d), P.p ∈ interior P.patch → Monotone P.p.mass →
      ∀ {K ε}, Match.Rich P K ε →
      ∀ (l : Bool → Option (SyncBranch d)) (u : PC d),
        (∀ b, l b ∈ Wing.choices P b) →
        (∀ b, Wing.wide P (l b) (pick b u)) →
        ∃ a X r S, Anchored M P l u a X r S

/-- Middle and endpoint estimates, going chronologically through the route. -/
structure Bridge (k : Knobs) (M : ℕ) (r : Route d)
    (K : ℕ → ℕ) (m : ℕ → Compact.Middle d) : Prop where
  grows : Tendsto K atTop atTop
  middle : Compact.Middle.Long k (k.lo 30700) M r.cut r.cut m
  through : ∀ᶠ j in atTop ×ˢ 𝓝 r.center,
    r.endpt true (K j.1) j.2 ∈ (m j.1).dom ∧
    (m j.1).iso.eval (r.endpt true (K j.1) j.2) = r.endpt false (K j.1) j.2
  est (b) : AEst atTop (fun _ => r.center) 1 (fun n => r.ep b (K n)) 1
  predict (b) : ∃ u ∈ 𝓝 r.center, Lab.Parallel (fun _ => u) (fun n => r.ep b (K n))

def BridgeTheorem : Prop :=
  ∀ {d}, d = 2 ∨ d = 3 →
    ∀ᶠ k in hierarchy, ∀ {M} (r : Route d), r.Ready M → ∃ K m, Bridge k M r K m

/-! ### Local epoch coordinates at a knot -/

namespace Engine

open NC

abbrev PK (d : ℕ) := Param × Knot (Center d)

def chart (e : Engine Param (Center d)) (b : Bool) (ε : ℝ) (z : PK d) :=
  e.loc b ε z.1 z.2

variable {e : Engine Param (Center d)} {b : Bool} {j : ℕ} {p : Param}
  {y : Knot (Center d)} {c : Center d}

structure Local (f : PK d → Loc d) (g : Loc d → PK d) (z : PK d) : Prop where
  write : NCAt f z
  read : NCAt g (f z)
  left_inv : ∀ᶠ u in 𝓝 z, g (f u) = u
  right_inv : ∀ᶠ x in 𝓝 (f z), f (g x) = x

/-- At a fixed dyadic scale we can go back and forth locally in NC
and analytically, even as masses and spin vary. -/
theorem Ready.chart (h : e.Ready p c) (hd : d = 2 ∨ d = 3)
    (hy : Regular (e.c p) y.1 y.2.2) (b : Bool) (j : ℕ) :
    Local (e.chart b (dy j)) (e.load b (dy j)) (p, y) := by
  have he := dy_pos j
  have ow : Out (e.κ p) b (dy j) (pcRead d (e.loc b (dy j) p y).2) := by
    dsimp only [loc, packed]
    rw [pcRead_write hd]
    exact out_toReduced hy h.k_pos b he
  have pos := h.k_nc.continuousAt.eventually (eventually_gt_nhds h.k_pos)
  have v : NCAt Prod.fst (p, y) := by nc
  have w : NCAt Prod.fst (e.loc b (dy j) p y) := by nc
  have z : NCAt (fun x : Loc d => (dy j, pcRead d x.2)) (e.loc b (dy j) p y) := by
    unfold dy; nc
  constructor
  · have r : NCAt (fun x => (dy j, x.2)) (p, y) := by unfold dy; nc
    have q := ((v.andThen h.k_nc).pair ((v.andThen h.c_nc).pair r)).andThen
      (hy.ncAt_toReduced _ b he)
    exact v.pair (q.andThen (ncAt_pcWrite hd _))
  · exact w.pair (((w.andThen h.k_nc).pair ((w.andThen h.c_nc).pair z)).andThen
      (ow.ncAt_toKnot h.k_pos _ he))
  · have q := (v.andThen h.c_nc).continuousAt.prodMk
      (continuousAt_snd.fst.prodMk continuousAt_snd.snd.snd)
    filter_upwards [q.eventually hy.eventually, v.continuousAt.eventually pos] with u hr hp
    dsimp only [load, Engine.chart, loc, packed]
    rw [pcRead_write hd, toKnot_toReduced hr hp b he]
  · have q := (w.andThen h.k_nc).continuousAt.prodMk z.continuousAt
    have pc := h.c_nc.continuousAt.eventually (eventually_gt_nhds h.c_pos)
    filter_upwards [q.eventually (ow.eventually h.k_pos he),
      w.continuousAt.eventually (pos.and pc)] with u hr hp
    dsimp only [load, Engine.chart, loc, packed]
    rw [hr.toReduced_toKnot hp.1 hp.2 he, pcWrite_read hd]

end Engine

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
