module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Sigma.Order

/-!
# Restriction: search/geometry interface

Works in the primary **emitter** lattice `X` of any positive mass.
No lift, category or arithmetic data. For a finite set of axes, allocate
pieces of the first axis to candidates, then refine the selected
pieces along each successive axis. Along any one search path, the
probes use increments of a common chain. This lets us analyze each
path without a joint law across paths. See
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.certificate` for the resulting finite estimate.

* `Race`: Parameters (a projection from the common setup).
* `Game`: books of position counts and prices, for one axis.
* `Issue`: games, witness samples, and observation schedules for one
  configuration of parameters, over all randomizations of placements.
* `Certificate`: condition on issues in the aggregate over configurations,
  expressed using credits at block-tuple level.

Scalar averages over finite types use `𝔼`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped BigOperators
open Finset

namespace BSD.H.Restrict.Geo

open P2 SharedCat

/-! ## Game data -/

/-- One configuration, projected to information relevant for the geometry
and observations. Centers are relative to the nominal position in units
of width. They are indexed first by bin, then by `Fin spots`. -/
structure Race (D : Type) where
  N : ℕ
  k : ℕ
  T : ℝ
  lam : ℝ
  K : D → ℝ
  spots : ℕ
  center : Fin k → Fin spots → ℝ

variable {k : ℕ} {D : Type}

/-- A position has a number of candidates allocated to it. Arranged in
blocks; individual info (also called price, the `I` from the search). -/
structure Game (k : ℕ) where
  seats : Fin k → ℕ
  price : (Σₗ b : Fin k, Fin (seats b)) → ℝ

namespace Game
variable (g : Game k)

abbrev Seat := Σₗ b : Fin k, Fin (g.seats b)

/-- Number of candidates allocated to one position. -/
def count (s : g.Seat) : ℕ := ⌊((k:ℝ)-1) * g.price s⌋₊

abbrev Bid (s : g.Seat) := Fin (g.count s)
abbrev Candidate := Σₗ s : g.Seat, g.Bid s
abbrev info (s : g.Seat) := g.price s

/-- Information needed for *one factor* on *one axis*.
`won`: Which candidate ended up chosen at this leaf?
`play s`: At that position, is our factor on some trial?
Geometry works with arbitrary plays (none at a position: spare label).
-/
structure Slip where
  won : g.Candidate
  play : (s : g.Seat) → Option (g.Bid s)

variable {g}

/-- On the winning trial, at that seat. -/
def Slip.active (x : g.Slip) (s : g.Seat) : Prop :=
  (x.play s).map (fun b ↦ (⟨s,b⟩ : g.Candidate)) = some x.won

end Game

/-- One factor across all axes. The winning center needn't be specified. -/
structure Page (g : D → Game k) where
  bin : Fin k
  slip : (i : D) → (g i).Slip

namespace Page
variable {g : D → Game k}

def wins (x : Page g) : (i : D) → (g i).Candidate :=
  fun i => (x.slip i).won

/-- Block tuple (not including the bin). -/
def blocks (x : Page g) : D → Fin k := fun i => (x.wins i).1.1

end Page

/-! ## Signals: linear combinations of observed cut increments -/

abbrev Signal (X : Type) := X →₀ ℝ

section
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]

def cov (u v : Signal X) : ℝ :=
  u.sum (fun x a => a * v.sum (fun y b => b * (size (x ⊓ y) / size (⊤:X))))

/-- Covariance with test on the same factor. -/
def against [CompleteSpace X] (u : Signal X) (f : Score X) : ℝ :=
  u.sum (fun x a => a * ((f.restrict x).trace / size (⊤:X)))

end

/-! ## Issues: games, witnesses and schedules -/

/-- The data for one page. Only finite supports needed. All cuts of all
signals lie together in one chain (on that page). `read` are witness
reconstructions (every center in the bin); `probe` the signals for trials.
Only probes at seats through winning candidate need be considered. -/
structure Script (r : Race D) (g : D → Game r.k) (X : Type) where
  cuts : Finset X
  read : Fin r.spots → Signal X
  pilot : Signal X
  probe : (i : D) → (g i).Seat → Signal X

variable {r : Race D} {X : Type}

namespace Script

variable {g : D → Game r.k} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable [CompleteSpace X]

/-- Normalized covariance against a test. The slope is chosen so that
`Q` sends constants to themselves. The path value of `Q` in
search is the average over all factors of this quantity. -/
def Q (s : Script r g X) (slope : ℝ) (c : Fin r.spots) (f : Score X) :=
  against (s.read c) f / slope

open scoped Classical in
structure OK (s : Script r g X) (x : Page g)
    (f : Fin r.spots → Score X) (slope gain intercept : ℝ) : Prop where
  chain : IsChain (· ≤ ·) (s.cuts : Set X)
  read_support (c) : (s.read c).support ⊆ s.cuts
  pilot_support : s.pilot.support ⊆ s.cuts
  probe_support (i p) : (s.probe i p).support ⊆ s.cuts

  read_pair (b c) :
    cov (s.read b) (s.read c) = 1 - |r.center x.bin b - r.center x.bin c|
  witness_le (c) : 1 ≤ against (s.read c) (f c)
  q_mono (c) {u v : Score X} (hu : u.Bounded) (hv : v.Bounded) (h : u ≤ v) :
    s.Q slope c u ≤ s.Q slope c v
  q_shift (c) {u : Score X} (hu : u.Bounded) (a : ℝ) :
    s.Q slope c (u.shift a) = s.Q slope c u + a
  q_scale (c) {u : Score X} {a : ℝ} (ha : 0 ≤ a) :
    s.Q slope c (u.scale a) = a * s.Q slope c u

  pilot_var : cov s.pilot s.pilot ≤ 1
  pilot_read (c) : r.T * cov s.pilot (s.read c) = intercept + gain * r.center x.bin c

  probe_var (i p) (hp : p ≤ (x.wins i).1) :
    cov (s.probe i p) (s.probe i p) = 2 * (g i).info p
  probe_pair {i j : D} {p q}
      (hne : (⟨i,p⟩ : Σ i, (g i).Seat) ≠ ⟨j,q⟩) :
    cov (s.probe i p) (s.probe j q) = 0
  probe_pilot (i p) : cov (s.probe i p) s.pilot = 0
  probe_read (i p c) :
    r.T * cov (s.probe i p) (s.read c) =
      if (x.slip i).active p then 2 * (g i).info p else 0

end Script

/-- All configuration data, with seeds for the placement randomization.
`sample` contains finitely many sampled witness flags **already standardized**.
One seed at a time: search need only union bound over the tuples of
candidates, bin, center (not seeds!). `slope` is about lam/T.
-/
structure Issue (r : Race D) (X : Type) [CompleteLattice X] where
  g : D → Game r.k
  slope : ℝ
  gain : ℝ
  intercept : ℝ
  Seed : Type
  [seeds : Fintype Seed]
  [nonempty : Nonempty Seed]
  sample : Seed → ((i : D) → (g i).Candidate) → Fin r.k → Fin r.spots → Score X
  script : Seed → Page g → Script r g X

attribute [instance] Issue.seeds Issue.nonempty

variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

structure Approximate (f : Score X) (Accept : Score X → Prop) (δ : ℝ) : Prop where
  bounded : f.Bounded
  norm : f.inner f = size (⊤:X)
  approximate : ∃ g, Accept g ∧ f.d₂ g ≤ δ

structure Ready (r : Race D) (i : D) (g : Game r.k) (η : ℝ) : Prop where
  seats_pos (b) : 0 < g.seats b
  count_pos (b) : 0 < g.count b
  price_lower (b) : r.T ≤ g.price b
  price_upper (b) : g.price b ≤ r.T ^ 2
  total_seats : Fintype.card g.Seat ≤ r.N ^ 8
  block_rate (b) : |(∑ t, (g.count ⟨b,t⟩ : ℝ)) - r.K i| ≤ η * r.K i

variable [LinearOrder D] [OrderBot D]

structure Issue.OK (u : Issue r X) (Accept : Score X → Prop) (δ η : ℝ) : Prop where
  ready (i) : Ready r i (u.g i) η
  slope_pos : 0 < u.slope
  slope_rate : |r.T * u.slope - r.lam| ≤ η * r.lam
  gain : (r.N : ℝ)^2 ≤ u.gain
  sample (e wins b c) : Approximate (u.sample e wins b c) Accept δ
  script (e x) :
    (u.script e x).OK x (u.sample e x.wins x.bin) u.slope u.gain u.intercept
  pilot (e x y) (h : x.slip ⊥ = y.slip ⊥) :
    (u.script e x).pilot = (u.script e y).pilot
  probe (e) (x y : Page u.g) (i p)
      (hx : p ≤ (x.wins i).1) (hy : p ≤ (y.wins i).1)
      (hub : i ≠ ⊥ → x.bin = y.bin) (prev : ∀ j < i, x.slip j = y.slip j)
      (play : ∀ q ≤ p, (x.slip i).play q = (y.slip i).play q) :
    (u.script e x).probe i p = (u.script e y).probe i p

/-! ## Trace balance -/

/-- For one test in [0,1], in a configuration, a bound on the
seed-average of `Q`, depending only on bin and block tuple. -/
structure Issue.Credit (u : Issue r X) (f : Score X)
    (b : Fin r.k → (D → Fin r.k) → ℝ) : Prop where
  nonneg (j bl) : 0 ≤ b j bl
  le_one (j bl) : b j bl ≤ 1
  le (x c) : 𝔼 e, (u.script e x).Q u.slope c f ≤ b x.bin x.blocks

variable [Fintype D] {Cfg : Type} [Fintype Cfg]

/-- The geometric game certificate required by the probability argument.
For arbitrarily close approximations (absolute d₂) provide valid issues
with acceptable approximated flags (membership in `Accept`, a predicate
on **standardized** scores). Also bound all relative errors by `η`.
-/
def Certificate (race : Cfg → Race D) (Accept : Cfg → Score X → Prop) (η : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ f : Score X, 0 ≤ f → f ≤ Score.const 1 →
    ∃ (u : (z : Cfg) → Issue (race z) X)
      (b : (z : Cfg) → Fin (race z).k → (D → Fin (race z).k) → ℝ),
      (∀ z, (u z).OK (Accept z) δ η) ∧ (∀ z, (u z).Credit f (b z)) ∧
      𝔼 z, max ((𝔼 j, 𝔼 bl, b z j bl) - f.trace / size (⊤:X)) 0 ≤ η

end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
