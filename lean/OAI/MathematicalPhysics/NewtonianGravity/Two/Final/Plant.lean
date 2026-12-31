module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trace
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Request
public import OAI.MathematicalPhysics.NewtonianGravity.Wide

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open Set Metric

/-- Data at all finite depths. -/
structure Stage (d : ℕ) where
  /-- Reference parameters (spin, first two masses). -/
  p : Param
  patch : Set Param
  req : SyncReq d
  /-- Base-two log of radix. -/
  radix : ℕ
  room : ℝ
  buffer : ℝ
  tolerance : ℝ
  cut : EpochCut
  /-- Action scale. -/
  S : ℕ → Param → ℝ
  /-- Limit of action scale divided by τ². -/
  χ : Param → ℝ
  /-- Charts: none = work, some b = seat on side b. -/
  chart : Option Bool → ℕ → Arr d
  thruWord : SyncBranch d → ℕ → List (Atom d)
  legWord : Bool → SyncBranch d → ℕ → List (Atom d)
  linkWord : Bool → ℕ → List (Atom d)
  /-- Common shift of scalar lift for through branches. -/
  bias : ℕ → Param → ℝ
  /-- Leg bias, seat to work (direction of prescribed word). -/
  legBias : Bool → SyncBranch d → ℕ → Param → ℝ

/-- An installation, including extended columns and limit maps. -/
structure Plant (d : ℕ) extends Stage d where
  /-- Requested closeness of extended columns to identity. -/
  error : ℝ
  /-- Extended column (in root units). -/
  co : Bool → ℕ → Loc d → PC d
  /-- Extended column with leg (in root units), using prescribed
  coordinates for each band. A single map works for all bands on a side. -/
  coLeg : Bool → ℕ → Loc d → PC d
  /-- Limiting column (in root units). -/
  limit : Bool → Loc d → PC d

namespace Stage
variable {d : ℕ} (P : Stage d)

def M : ℝ := (2:ℝ) ^ P.radix
def τ (i : ℕ) : ℝ := (P.M ^ i)⁻¹

theorem M_pos : 0 < P.M := pow_pos zero_lt_two _
theorem τ_pos (i) : 0 < P.τ i := inv_pos.2 (pow_pos P.M_pos _)

abbrev R : ℝ := P.req.radius

/-- Either side's legs. -/
def legs : Bool → Set (SyncBranch d)
  | false => P.req.send
  | true => P.req.recv

/-- Scale ratio. -/
def factor (i : ℕ) (p : Param) : ℝ := P.S i p / P.τ i ^ 2

/-- Level-coordinate primitive. -/
def gauge (i : ℕ) : Prim d := Prim.level (P.S i)

/-- Either seat or work. -/
def port (c : Option Bool) (i : ℕ) : Anchor d :=
  ⟨P.cut, P.gauge i, P.chart c i⟩

def seat (b : Bool) (i : ℕ) : Anchor d := P.port (some b) i

def work (i : ℕ) : Anchor d := P.port none i

/-- Through instruction (work to work). -/
def thru (t : SyncBranch d) (i : ℕ) : Trip d :=
  ⟨P.work i, P.work i, P.thruWord t i⟩

/-- Transfer. -/
def leg (b : Bool) (t : SyncBranch d) (i : ℕ) : Trip d :=
  .oriented b (P.work i) (P.seat b i) (P.legWord b t i)

/-- Link from child i+1. -/
def link (b : Bool) (i : ℕ) : Trip d :=
  .oriented b (P.seat b (i+1)) (P.seat b i) (P.linkWord b i)

/-- Nominal link model toward root. -/
def linkModel (z : PC d) : PC d :=
  ((P.M ^ 3)⁻¹ • z.1, P.M • z.2)

/-- Column, in seat coordinates. -/
def col (b : Bool) : ℕ → Trip d
  | 0 => .nil (P.seat b 0)
  | i + 1 => .concat (P.link b i) b (col b i)

/-- Column, with leg included (toward root, this starts in work coordinates). -/
def reach (b : Bool) (t : SyncBranch d) (i : ℕ) : Trip d :=
  .concat (P.leg b t i) b (P.col b i)

/-- Depth to root units: (u,v) ↦ (Y,X). Position (wide) first, momentum (narrow)
second, both here and for every `PC`. -/
def units (i : ℕ) (z : PC d) : PC d :=
  (P.τ i ^ 3 • z.1, (P.τ i)⁻¹ • z.2)

/-- Root to depth units: (Y,X) ↦ (u,v). -/
def depth (i : ℕ) (z : PC d) : PC d :=
  ((P.τ i ^ 3)⁻¹ • z.1, P.τ i • z.2)

/-! ### Domains -/

/-- Seats in root units; extended columns are estimated here. -/
def box : Set (PC d) := closedBall 0 P.R

/-- Chart domain at each depth/port (contains at least `box`). -/
def disk : Set (PC d) := closedBall 0 P.room

/-- Nominal branch input (of the word), with buffer. -/
def input (t : SyncBranch d) : Set (PC d) := cthickening P.buffer t.dom

/-- Nominal branch output (of the word), with buffer. -/
def output (t : SyncBranch d) : Set (PC d) := t.word.act '' P.input t

/-- Link domain toward root. -/
def strip : Set (PC d) := {z | ‖z.1‖ ≤ 2*P.R ∧ ‖z.2‖ ≤ 2*P.R / P.M}

/-- Actual column domain toward root, in depth coordinates. -/
def thin (i : ℕ) : Set (PC d) := {z | ‖z.1‖ ≤ P.R ∧ ‖z.2‖ ≤ P.τ i * P.R}

/-- When including a leg, the band in prescribed seat coordinates to which
the column applies. (Work coordinates are `t.word.act` applied to this band.) -/
def band (t : SyncBranch d) (i : ℕ) : Set (PC d) :=
  P.thin i ∩ cthickening (P.buffer/2) t.dom

end Stage
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

variable {d : ℕ}

def Nested (K : Set (PC d)) (cut : EpochCut) (patch : Set Param)
    (chart : Option Bool → ℕ → Arr d) : Prop :=
  ∀ p ∈ patch, ∃ y, cut.At (p, y) ∧ ∃ C > 0,
    ∀ i c, ∀ x ∈ K, dist ((chart c (i + 1)).red p x) y ≤ C * (1 / 10 : ℝ) ^ i

def Stage.Nested (P : Stage d) : Prop := Final.Nested P.disk P.cut P.patch P.chart

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Installation validity

`Plant.Valid k N C` includes:
* Genuine physical interpretation on all the indicated boxes, as
  well as the lifts and path estimates with absolute cost exponent C.
* Chart separation and reproduction with power N (including
  synchronized bias).
* Extended columns converging in C^(k+1) with power N, jets of the
  forms through order k.

There are estimates on two different scales: seen in the depth coordinates
of the prescription, and in root units. A third (typically very small)
scale, also polynomial in τ, suffices for local estimates between marked
cuts on the physical trajectories including endpoints.

All estimates are over fixed parameter patches in spin and masses,
not shrinking with depth.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open Set Metric Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Analytic big-O on a fixed complex neighborhood, uniformly for all depths. -/
abbrev AAll (s : Set E) (f : ℕ → E → F) (w : ℕ → ℝ) : Prop :=
  AEst (wide ⊤ (fun _ => s)) Prod.snd (fun _ => 1) (fun z => f z.1) (fun z => w z.1)

variable {d : ℕ}

namespace Stage
variable (P : Stage d)

/-- Envelopes containing all points of the buffered branch,
allowing either direction to be used. They just allow for displacement
by `tolerance ≤ buffer` from the nominal branch input/output. -/
def inBox (t : SyncBranch d) : Set (PC d) :=
  cthickening P.buffer (P.input t)

def outBox (t : SyncBranch d) : Set (PC d) :=
  cthickening P.buffer (P.output t)

structure Spaced (s : Set (SyncBranch d)) : Prop where
  in_sep : s.PairwiseDisjoint P.inBox
  out_sep : s.PairwiseDisjoint P.outBox
  inside : ∀ t ∈ s, P.inBox t ⊆ P.disk ∧ P.outBox t ⊆ P.disk

/-- Separation and room for all the boxes. In particular, seat bands
avoid the central region where the child's link arrives (or departs). -/
structure Spacing : Prop where
  room : 4 * P.R ≤ P.room
  thru : P.Spaced P.req.thru
  legs (b) : P.Spaced (P.legs b)
  send : ∀ t ∈ P.req.send, ∀ u ∈ P.req.thru, Disjoint (P.outBox t) (P.inBox u)
  recv : ∀ t ∈ P.req.recv, ∀ u ∈ P.req.thru, Disjoint (P.outBox t) (P.outBox u)
  band (b) : ∀ t ∈ P.legs b, ∀ z ∈ P.inBox t,
    ‖z‖ < P.R ∧ 2 * P.R / P.M ^ 3 + P.buffer < ‖z.1‖

/-- Scale estimates; `factor` tends to `χ`. -/
structure Scale (N : ℕ) : Prop where
  positive (i) : ∀ p ∈ P.patch, 0 < P.S i p
  limit : ∀ p ∈ P.patch, 0 < P.χ p ∧ AnalyticAt ℝ P.χ p
  bound : AAll P.patch P.factor 1
  inv : AAll P.patch (fun i p => (P.factor i p)⁻¹) 1
  rate : AAll P.patch (fun i p => P.factor i p - P.χ p) (fun i => P.τ i ^ N)

/-- Each chart embeds `disk` into the common section, on a port of its
own; the gauge condition means in particular that the reduced symplectic
form pulls back to the standard form times `S`. -/
structure Charts : Prop where
  good (c i) : ∀ x ∈ P.patch ×ˢ P.disk,
    (P.chart c i).Reg (P.gauge i) (epochPrim d) x ∧ P.cut.At ((P.chart c i).eval x)
  disjoint (i) : ∀ p ∈ P.patch, Pairwise fun c c' =>
    Disjoint ((P.chart c i).red p '' P.disk) ((P.chart c' i).red p '' P.disk)
  red (c) : AAll (P.patch ×ˢ P.disk) (fun i => (P.chart c i).f) 1
  scalar (c) : AAll (P.patch ×ˢ P.disk) (fun i => (P.chart c i).K) 1

/-- Path estimates over all depths, specifying a domain, orientation and
whether an empty trip is allowed. Pool consists only of legitimate atoms;
see `Trip.Safe` and `Atom.Legit`. -/
structure Path (C : ℕ) (T : ℕ → Trip d) (rev : Bool) (s : ℕ → Set (PC d))
    (allow : ℕ → Prop := fun _ => False) : Prop where
  safe : Trip.Safe Atom.Legit (fun y => P.τ y.1) C
    (wide ⊤ (fun i => P.patch ×ˢ s i)) (fun y => T y.1) rev Prod.snd
    (fun y => ((T y.1).map rev).eval y.2)
  nontrivial (i) : allow i ∨ (T i).word ≠ []

/-- Reproduction on a buffer with error O(τ^N); also through one spatial
derivative at most the chosen tolerance times τ^N. -/
structure Approx (N : ℕ) (s : Set (PC d)) (f : ℕ → Loc d → PC d) (g : PC d → PC d) :
    Prop where
  estimate : AAll (P.patch ×ˢ s) (fun i x => f i x - g x.2) (fun i => P.τ i ^ N)
  small (i) : ∀ p ∈ P.patch, ∀ z ∈ s,
    CBound 1 (fun z => f i (p,z) - g z) z (P.tolerance * P.τ i ^ N)

structure Track (N C : ℕ) (s : Set (PC d)) (T : ℕ → Trip d) (rev : Bool)
    (w : Word d) (h : ℕ → Param → ℝ) : Prop where
  path : P.Path C T rev (fun _ => s)
  approx : P.Approx N s (fun i => ((T i).map rev).f) w.act
  scalar : AAll (P.patch ×ˢ s)
    (fun i x => ((T i).map rev).K x - P.S i x.1 * w.K x.2 - h i x.1)
    (fun i => P.τ i ^ (N+2))

structure Works (N C : ℕ) (t : SyncBranch d) (T : ℕ → Trip d) (rev : Bool)
    (h : ℕ → Param → ℝ) : Prop where
  along : P.Track N C (P.input t) T rev t.word h
  against : P.Track N C (P.output t) T (!rev) t.word.rev (fun i p => -h i p)

/-- At-most-polynomial expense (`C` absolute). -/
def BiasBound (C : ℕ) (h : ℕ → Param → ℝ) : Prop :=
  AAll P.patch h (fun i => (P.τ i ^ C)⁻¹)

/-- Validity for the finite data. -/
structure Valid (N C : ℕ) : Prop where
  req : P.req.Valid
  radix : 0 < P.radix
  compact : IsCompact P.patch
  center : P.p ∈ interior P.patch
  params : ∀ p ∈ P.patch, p.Valid
  positive : 0 < P.tolerance
  buffer : P.tolerance ≤ P.buffer
  spacing : P.Spacing
  scale : P.Scale N
  charts : P.Charts
  bias : P.BiasBound C P.bias
  legBias (b) : ∀ t ∈ P.legs b, P.BiasBound C (P.legBias b t)
  thru : ∀ t ∈ P.req.thru, P.Works N C t (P.thru t) false P.bias
  leg (b) : ∀ t ∈ P.legs b, P.Works N C t (P.leg b t) (!b) (P.legBias b t)
  link (b) : P.Path C (P.link b) b (fun _ => P.strip)
  approx (b) : P.Approx N P.strip (fun i => ((P.link b i).map b).f) P.linkModel

end Stage

namespace Plant
variable (P : Plant d)

/-- In root seat coordinates and physical action units, symplectic form
pulled back by the limiting column, tested on two constant vectors. -/
def plaqueForm (b : Bool) (u v : PC d) (x : Loc d) : ℝ :=
  P.S 0 x.1 * std d (fderiv ℝ (P.limit b) x (0,u)) (fderiv ℝ (P.limit b) x (0,v))

/-- Globally close to identity in spatial C¹. -/
def Close (f : Loc d → PC d) : Prop :=
  ∀ p ∈ P.patch, ∀ z, CBound 1 (fun z => f (p,z) - z) z P.error

/-- Extended columns converge in C^(k+1) on a fixed neighborhood of the
parameter patch (including mixed derivatives in parameters / root units)
at rate τ^N. -/
structure Extension (k N : ℕ) (b : Bool) (f : ℕ → Loc d → PC d) : Prop where
  close (i) : P.Close (f i)
  rate : CEst (k+1) (wide ⊤ (fun _ : ℕ => P.patch ×ˢ univ)) Prod.snd (fun _ => 1)
    (fun y => f y.1 - P.limit b) (fun y => P.τ y.1 ^ N)

/-- Reproduction and path validity for an installation, with column
jet order `k`, approximation power `N`, absolute cost exponent `C`. -/
structure Valid (k N C : ℕ) : Prop extends Stage.Valid P.toStage N C where
  tolerance : P.tolerance ≤ P.error
  error : P.error ≤ min (1/2) P.R
  bound (b) : CEst (k+1) (𝓟 (P.patch ×ˢ univ)) id (fun _ => 1)
    (fun _ x => P.limit b x - x.2) (fun _ => 1)
  close (b) : P.Close (P.limit b)
  jet (b) : ∀ x ∈ P.patch ×ˢ P.box, x.2.1 = 0 → ∀ u v, ∀ j ≤ k,
    iteratedFDeriv ℝ j (P.plaqueForm b u v) x =
    iteratedFDeriv ℝ j (fun y => P.χ y.1 * std d u v) x
  co (b) : P.Extension k N b (P.co b)
  coLeg (b) : P.Extension k N b (P.coLeg b)
  col (b) : P.Path C (P.col b) b P.thin (· = 0)
  reach (b) : ∀ t ∈ P.legs b, P.Path C (P.reach b t) b (fun i => t.word.act '' P.band t i)
  agree (b i) : ∀ x ∈ P.patch ×ˢ P.thin i, ∀ᶠ y in 𝓝 x,
    P.co b i (y.1, P.units i y.2) = ((P.col b i).map b).f y

  agreeLeg (b i) : ∀ t ∈ P.legs b, ∀ x ∈ P.patch ×ˢ P.band t i, ∀ᶠ y in 𝓝 x,
    P.coLeg b i (y.1, P.units i y.2) = ((P.reach b t i).map b).f (y.1, t.word.act y.2)
  /-- In unscaled coordinates (u,X), analytic bounds on a fixed complex buffer. -/
  analytic (b) : AAll (P.patch ×ˢ P.box)
    (fun i x => ((P.col b i).map b).f (x.1, x.2.1, P.τ i • x.2.2)) 1
  analyticLeg (b) : ∀ t ∈ P.legs b,
    AEst (wide ⊤ (fun i =>
      P.patch ×ˢ {z ∈ P.box | (z.1, P.τ i • z.2) ∈ P.band t i})) Prod.snd 1
      (fun y x => ((P.reach b t y.1).map b).f
        (x.1, t.word.act (x.2.1, P.τ y.1 • x.2.2))) 1

end Plant
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Parallel evaluation: installation interface

Cf. "Prediction on covered bands". Uniform NC statements on the same
domains as the installation validity estimates, including:

* Earlier depth queries anchored at *every* depth, on all the chart disks.
* Trip queries (see `Trip.FastOn`), on columns, transfers, links,
  and throughs, even including intermediate cuts identified by index.
* Also uniform algorithms for the column **extensions**, even the limits.
  This is convenient for the inverse algorithm.

Only values are specified here; with buffers and analytic (or high
finite smoothness) estimates this also gives jets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open NC Set

variable {d : ℕ}

namespace Stage
variable (P : Stage d)

/-- Algorithm in both directions on the nominal branch input/output sets. -/
structure FastBranch (t : SyncBranch d) (T : ℕ → Trip d) (rev : Bool) : Prop where
  along : Trip.FastOn T rev (fun _ => P.patch ×ˢ P.input t)
  against : Trip.FastOn T (!rev) (fun _ => P.patch ×ˢ P.output t)

/-- Algorithms through the single-link stage. -/
structure Fast : Prop where
  S : DepthNC P.S P.patch
  χ : NCOn P.χ P.patch
  chart (c) : DepthNC (fun i => (P.chart c i).f) (P.patch ×ˢ P.disk)
  chart_K (c) : DepthNC (fun i => (P.chart c i).K) (P.patch ×ˢ P.disk)
  bias : DepthNC P.bias P.patch
  legBias (b) : ∀ t ∈ P.legs b, DepthNC (P.legBias b t) P.patch
  thru : ∀ t ∈ P.req.thru, P.FastBranch t (P.thru t) false
  leg (b) : ∀ t ∈ P.legs b, P.FastBranch t (P.leg b t) (!b)
  link (b) : Trip.FastOn (P.link b) b (fun _ => P.patch ×ˢ P.strip)

end Stage

/-- Algorithms through the entire column. -/
structure Plant.Fast (P : Plant d) : Prop extends Stage.Fast P.toStage where
  co (b) : DepthNC (P.co b) (P.patch ×ˢ univ)
  coLeg (b) : DepthNC (P.coLeg b) (P.patch ×ˢ univ)
  limit (b) : NCOn (P.limit b) (P.patch ×ˢ univ)
  col (b) : Trip.FastOn (P.col b) b (fun i => P.patch ×ˢ P.thin i)
  reach (b) : ∀ t ∈ P.legs b,
    Trip.FastOn (P.reach b t) b (fun i => P.patch ×ˢ (t.word.act '' P.band t i))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
