module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Estimate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The session interface

This file documents interfaces for implementing one renewal scheme.
Given `Session.Valid`, we get

* elementary predictions `Predictive` (`PredictSpec`, proved in `Predict`),
* `Fast` (`ParallelSpec`, proved in `Parallel`),
* estimates for tours, with suitable accuracy (`BiasSpec`, proved in `Bias`).

See `Foundation` for setting up a session, `Compiler` for realizing an
installation with it.
-/

/-!
## The analytic hierarchy for the installation

This structure is the interface between setting up the root and analyzing
the lifts, paths and predictions. It records (in addition to scheme data)
only root-level data. Most importantly, these include a finite collection
of actual physical passages on a common cut.

* A `Session` uses `Renewal` for an enlarged list `m`. Its estimates are
  already cast as uniform for all depths.
* The table `table i p` is again that of *right errors*. At the root it is
  determined by `root` (reduced charts) and those physical passages.
* See `Renewal.Spec` and `Renewal.Output` for `Scheme`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal NC Set
open scoped Topology

variable {d : ℕ}

structure Session (m : Machine d) where
  q : Request d
  s : Scheme m
  radix : ℕ
  N : ℕ
  p : Param
  patch : Set Param
  cut : EpochCut
  scale : Param → ℝ
  root : m.Phase → Param → Equiv.Perm (PC d)
  atom : m.Edge → Atom d

namespace Session

variable {m : Machine d} (D : Session m)

def M : ℝ := (2:ℝ)^D.radix

def τ (i : ℕ) : ℝ := (D.M ^ i)⁻¹

def rootTable (p : Param) : Table m := fun e =>
  (((D.root e.src p).trans ((D.atom e).map.red p)).trans
    (D.root e.tgt p).symm).trans e.G.symm

def table (i : ℕ) (p : Param) : Table m :=
  D.s.level (D.rootTable p) i

def rootMap (a : m.Phase) (x : Loc d) : PC d := D.root a x.1 x.2

def S (i : ℕ) (p : Param) : ℝ :=
  D.scale p * ∏ j ∈ Finset.range i, D.s.ratio D.M (D.table j p)

def factor (i : ℕ) (p : Param) : ℝ := D.S i p / D.τ i ^ 2

def χ (p : Param) : ℝ :=
  D.scale p * ∏' i : ℕ, D.s.factor (D.table i p) ^ 2

@[simp] theorem S_zero (p : Param) : D.S 0 p = D.scale p := by simp [S]

theorem S_succ (i : ℕ) (p : Param) :
    D.S (i+1) p = D.S i p * D.s.ratio D.M (D.table i p) := by
  simp only [S, Finset.prod_range_succ, mul_assoc]

/-- Germ of conformality with ratio `a`, preserving parameters. -/
def Germ (g : Param → Equiv.Perm (PC d)) (a : Param → ℝ) (x : Loc d) : Prop :=
  ∀ᶠ y in 𝓝 x,
    Symp.Preserves (a y.1 • std d) (std d) (fderiv ℝ (g y.1) y.2)

structure RootOK : Prop where
  compact : IsCompact D.patch
  center : D.p ∈ interior D.patch
  params : ∀ p ∈ D.patch, p.Valid
  scale : ∀ p ∈ D.patch, 0 < D.scale p ∧ NCAt D.scale p
  nc (a) : ∀ x ∈ D.patch ×ˢ m.disk, NCAt (D.rootMap a) x
  germ (a) : ∀ x ∈ D.patch ×ˢ m.disk, Germ (D.root a) D.scale x
  here (a) : ∀ x ∈ D.patch ×ˢ m.disk, D.cut.At (x.1, D.rootMap a x)
  disjoint : ∀ p ∈ D.patch, Pairwise fun a b =>
    Disjoint (D.root a p '' m.disk) (D.root b p '' m.disk)
  legit (e) : (D.atom e).Legit
  src (e) : (D.atom e).src = D.cut
  dst (e) : (D.atom e).dst = D.cut
  core (e : m.Edge) : ∀ x ∈ D.patch ×ˢ e.K, (x.1, D.rootMap e.src x) ∈ (D.atom e).core
  tableNC (e : m.Edge) (b : Bool) : ∀ x ∈ D.patch ×ˢ e.K,
    NCAt (fun y : Loc d => orient b (D.rootTable y.1 e) y.2) x

structure Estimates (K : Set (PC d)) (f : Table m → Equiv.Perm (PC d)) : Prop where
  bound : AAll (D.patch ×ˢ K) (fun i x => f (D.table i x.1) x.2) 1
  rate : AAll (D.patch ×ˢ K)
    (fun i x => f (D.table i x.1) x.2 - f nominal x.2) (fun i => D.τ i ^ D.N)

structure Stable : Prop where
  req : D.q.Valid
  planned : D.s.Planned D.q D.M
  radix : 0 < D.radix
  power : 1 ≤ D.N
  root : D.RootOK
  safe (i) : ∀ p ∈ D.patch, D.s.Safe D.q D.M (1/10) (D.table i p)
  germ (i a) : ∀ x ∈ D.patch ×ˢ m.disk,
    Germ (fun p => D.s.emb (D.table i p) a)
      (fun p => D.s.ratio D.M (D.table i p)) x
  table (e : m.Edge) (b : Bool) : D.Estimates e.K (fun T => orient b (T e))
  emb (a) : D.Estimates m.disk (fun T => D.s.emb T a)
  link (b) : D.Estimates (D.q.band D.M) (fun T => D.s.link T b)
  place (e : m.Edge) (u) (a) : u ++ [a] <+: D.s.sub e →
    D.Estimates e.K (fun T => D.s.place T e u)
  linkPlace (b u a) : u ++ [a] <+: D.s.linkPath b →
    D.Estimates (D.q.band D.M) (fun T => D.s.linkPlace T b u)
  factorRate : AAll D.patch (fun i p => D.s.factor (D.table i p) - 1)
    (fun i => D.τ i ^ D.N)

  safe_nominal : D.s.Safe D.q D.M (1/10) nominal

structure Valid : Prop extends D.Stable where
  positive (i) : ∀ p ∈ D.patch, 0 < D.S i p ∧ AnalyticAt ℝ (D.S i) p
  S : AAll D.patch D.S (fun i => D.τ i ^ 2)
  limit : ∀ p ∈ D.patch, 0 < D.χ p ∧ AnalyticAt ℝ D.χ p
  bound : AAll D.patch D.factor 1
  inv : AAll D.patch (fun i p => (D.factor i p)⁻¹) 1
  rate : AAll D.patch (fun i p => D.factor i p - D.χ p) (fun i => D.τ i ^ D.N)

def Small (δ : ℝ) : Prop :=
  ∀ i, ∀ p ∈ D.patch,
    D.s.Compared D.q D.M (D.table i p) nominal 2 (δ * D.τ i ^ D.N)

end Session
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-! ## Some basic session lemmas -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal Filter Set Metric

namespace Session

variable {d : ℕ} {m : Machine d} (D : Session m)

lemma M_pos : 0 < D.M := pow_pos zero_lt_two _

lemma one_le_M : 1 ≤ D.M := one_le_pow₀ one_le_two

lemma τ_pos (i : ℕ) : 0 < D.τ i := inv_pos.mpr (pow_pos D.M_pos _)

lemma τ_le_one (i : ℕ) : D.τ i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ D.one_le_M)

namespace Stable

variable {D} (h : D.Stable)
include h

lemma τ_le (i : ℕ) : D.τ i ≤ (2 ^ i)⁻¹ :=
  inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_left₀ zero_le_two h.planned.radix _)

lemma rate_le (i : ℕ) : D.τ i ^ D.N ≤ D.τ i :=
  pow_le_of_le_one (D.τ_pos i).le (D.τ_le_one i) (Nat.ne_zero_of_lt h.power)

lemma len_pos : 0 < D.s.len := Nat.zero_lt_of_lt h.planned.len_lb

lemma regular : m.Regular := h.planned.enlarges.toRegular

lemma radius_pos : 0 < m.radius := h.req.pos.trans h.planned.enlarges.radius

lemma edge_disk (e : m.Edge) : e.K ⊆ m.disk :=
  (h.regular.input e).trans ball_subset_closedBall

lemma band_disk : D.q.band D.M ⊆ m.disk := by
  intro x hx
  change x ∈ closedBall 0 _
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact (max_le hx.1 (hx.2.trans (div_le_self h.req.pos.le D.one_le_M))).trans
    h.planned.enlarges.radius.le

end Stable
end Session
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Elementary trip estimates

From the one-generation estimates of the renewal scheme to arbitrary
depth. Cf. `pred:through`, `pred:power`. Here we define the actual charts
and itineraries, and state the contract on them.

* One section, with multiple phase charts at each depth. The scale for
  each depth is as given by Session.
* The chart scalar is fixed by the radial construction on the phase disk
  for the **whole** chart. This avoids even having to remember scalar
  constants for the individual child-to-parent embeddings: their lifts
  are obtained by composing with the inverse parent chart (recall anchoring
  adds initial and subtracts final corrections). This is just a choice of
  the parameter-dependent integration constants in `pred:primitive`.
* Each through substitution is an actual itinerary. So is a link, in
  the direction toward root for sending links and opposite for receiving
  links. Trip estimates take the cuts in the physical word as marks.
* `Slim` for an elementary through: uniformly bounded reduced maps
  and prefixes on **fixed** complex tubes, polynomial K cost there,
  including for **every prefix**. Similarly links, going toward root.
  We can thus handle any fixed word of throughs without paying an exponent
  depending on the word length.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal

variable {d : ℕ}

/-- Potential by radial integration for the primitive difference,
parameters carried along. -/
def radialK (f : Loc d → PC d) (s t : Prim d) (x : Loc d) : ℝ :=
  ∫ r in (0 : ℝ)..1,
    let y := (x.1, r • x.2)
    t.beta (y.1, f y) (fderiv ℝ f y (0, x.2)) - s.beta y x.2

namespace Session

variable {m : Machine d} (D : Session m)

def chart : ℕ → m.Phase → Param → Equiv.Perm (PC d)
  | 0 => D.root
  | i+1 => fun a p => (D.s.emb (D.table i p) a).trans (chart i m.cut p)

def chartMap (i : ℕ) (a : m.Phase) (x : Loc d) : PC d := D.chart i a x.1 x.2

/-- A phase's anchor, mapping the level disk into the common root cut. -/
def anchor (i : ℕ) (a : m.Phase) : Anchor d :=
  let s := Prim.level (D.S i)
  ⟨D.cut, s, ⟨D.chart i a, radialK (D.chartMap i a) s (epochPrim d)⟩⟩

def word : ℕ → m.Edge → List (Atom d)
  | 0 => fun e => [D.atom e]
  | i+1 => fun e => (D.s.sub e).flatMap (word i)

/-- One elementary through. -/
def trip (i : ℕ) (e : m.Edge) : Trip d :=
  ⟨D.anchor i e.src, D.anchor i e.tgt, D.word i e⟩

/-- Link. The `b`-orientation goes from depth `i+1` to `i`. -/
def link (i : ℕ) (b : Bool) : Trip d :=
  .oriented b (D.anchor (i+1) (m.port b)) (D.anchor i (m.port b))
    ((D.s.linkPath b).flatMap (D.word i))

/-- Throughs in succession (for a trail `a → b`). -/
def tour (i : ℕ) (a : m.Phase) (l : List m.Edge) (b : m.Phase) : Trip d :=
  ⟨D.anchor i a, D.anchor i b, l.flatMap (D.word i)⟩

def Slim (t : ℕ → Trip d) (rev : Bool) (s : Set (PC d)) : Prop :=
  Trip.Slim Atom.Legit (fun y => D.τ y.1) 2 (wide ⊤ (fun _ => D.patch ×ˢ s))
    (fun y => t y.1) rev Prod.snd (fun y => ((t y.1).map rev).eval y.2)

structure Predictive : Prop where
  reg (i a) : ∀ x ∈ D.patch ×ˢ m.disk, (D.anchor i a).Reg x
  here (i a) : ∀ x ∈ D.patch ×ˢ m.disk, D.cut.At ((D.anchor i a).push.eval x)
  disjoint (i) : ∀ p ∈ D.patch, Pairwise fun a b =>
    Disjoint (D.chart i a p '' m.disk) (D.chart i b p '' m.disk)
  red (a) : AAll (D.patch ×ˢ m.disk) (fun i => (D.anchor i a).push.f) 1
  scalar (a) : AAll (D.patch ×ˢ m.disk) (fun i => (D.anchor i a).push.K) 1
  nil (a) : D.Slim (fun i => .nil (D.anchor i a)) false m.disk
  trip (e : m.Edge) : D.Slim (fun i => D.trip i e) false e.K
  link (b) : D.Slim (fun i => D.link i b) b (D.q.band D.M)

end Session

def PredictSpec : Prop := ∀ {d} {m : Machine d} {D : Session m}, D.Valid → D.Predictive

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Array theorem (§ Parallel): contract

`Predictive` supplies estimates on elementary trips and charts (see
`PredictSpec`). Here we assert uniform NC evaluation throughout the
session. In particular:

* arbitrary depth (polynomial in context size), and even the limiting scale,
* both ends of every through/link on its valid set, even starting
  at the **output** of a map with the promise that the input belonged
  to that set,
* random access to the map and lift at any intermediate atom boundary.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal NC

variable {d : ℕ} {m : Renewal.Machine d}

structure Session.Fast (D : Session m) : Prop where
  S : DepthNC D.S D.patch
  χ : NCOn D.χ D.patch
  chart (a) : DepthNC (fun i => (D.anchor i a).push.f) (D.patch ×ˢ m.disk)
  chart_K (a) : DepthNC (fun i => (D.anchor i a).push.K) (D.patch ×ˢ m.disk)
  trip (e : m.Edge) : Trip.FastOn (fun i => D.trip i e) false (fun _ => D.patch ×ˢ e.K)
  link (b) : Trip.FastOn (fun i => D.link i b) b (fun _ => D.patch ×ˢ D.q.band D.M)

def ParallelSpec : Prop :=
  ∀ {d} {m : Renewal.Machine d} {D : Session m}, D.Valid → D.Predictive → D.Fast

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal Filter
open scoped Topology

namespace Session

variable {d : ℕ} {m : Machine d} (D : Session m)

/-- Reads within domain along a tour, specified by orientation and
starting set. -/
def Tight (l : List m.Edge) (rev : Bool) (s : Set (PC d)) : Prop :=
  ∀ i, ∀ x ∈ D.patch ×ˢ s, ∀ u e, u ++ [e] <+: l →
    Sync.probe l rev u (D.table i x.1) x.2 ∈ e.K

/-- Common bias formula. -/
def bias (seed : m.Edge → PC d) (l : List m.Edge) (i : ℕ) (p : Param) : ℝ :=
  (l.map fun e =>
    (D.trip i e).go.K (p,seed e) - D.S i p * e.word.K (seed e)).sum

theorem bias_perm (seed : m.Edge → PC d) {l l' : List m.Edge} (h : l.Perm l') :
    D.bias seed l = D.bias seed l' :=
  funext fun _ => funext fun _ => (h.map _).sum_eq

/-- Estimates in one orientation of a tour. -/
structure Tracks (a : m.Phase) (l : List m.Edge) (b : m.Phase)
    (rev : Bool) (s : Set (PC d)) (w : Word d) (h : ℕ → Param → ℝ) (ε : ℝ) : Prop where
  tight : D.Tight l rev s
  error : AAll (D.patch ×ˢ s)
    (fun i x => ((D.tour i a l b).map rev).f x - w.act x.2) (fun i => D.τ i ^ D.N)
  small (i) : ∀ p ∈ D.patch, ∀ z ∈ s,
    CBound 1 (fun z => ((D.tour i a l b).map rev).f (p,z) - w.act z) z (ε * D.τ i ^ D.N)
  scalar : AAll (D.patch ×ˢ s)
    (fun i x => ((D.tour i a l b).map rev).K x - D.S i x.1 * w.K x.2 - h i x.1)
    (fun i => D.τ i ^ (D.N+2))

end Session

/-- With all table errors sufficiently small (δ), both directions of the
tour satisfy the prescribed estimates, to a given tolerance ε.
Also the bias itself has at-most-polynomial cost. -/
def BiasSpec : Prop :=
  ∀ {d} {m : Machine d}, m.Regular →
    ∀ {a b l s w}, Sync.Realizes a b (m := m) l s w → IsCompact s →
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ {D : Session m}, D.Valid → D.Small δ → D.Predictive →
    ∀ {seed : m.Edge → PC d}, (∀ e : m.Edge, seed e ∈ e.K) →
    D.Tracks a l b false s w (D.bias seed l) ε ∧
    D.Tracks a l b true (w.act '' s) w.rev (-D.bias seed l) ε ∧
    AAll D.patch (D.bias seed l) (fun i => (D.τ i ^ 2)⁻¹)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
