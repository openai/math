module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunLocal

/-!
# Boards, sorting and steppers

Two internal families to be constructed.

* The sorting rule ("geometry"). Many outgoing candidate steps,
  partitioned into bins with exact disjointness of allowed outputs.
* A stepper: for each candidate, a single transfer giving allowed outgoing
  states. We'll get it by gluing local (single-bin) transfers.

On each board, the time-grid setup can actually be arbitrary, with dimensions
set by D. We require that each tile participates in almost all candidate steps.
See `Sort`, `Recur`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)
open Scan

def count [Cur] (c : Clock) : ℕ := ⌈c.D.val ^ 2⌉₊
def options [Cur] (c : Clock) : Finset ℕ := .range (count c)

variable [Epoch] {R : Region} {k : Shape}

section
variable [Cur]

def pose (s : ℝ) (i : R.Tile) : Node := (s, R.grid.phase i)

/-- Allowed output. -/
def Accepts (R : Region) (d : ℝ) (reach : Reach) (spill : Bool) (p q : Node) : Prop :=
  reach spill p q ∧ Away R.rulings (d^8) q.pt

structure Board (R : Region) where
  s : ℝ
  t : ℕ → ℝ
  tiles : Finset R.Tile

namespace Board
variable (p : Board R)

structure Grid (c : Clock) : Prop where
  sep : ∀ h ∈ options c, Sep c.d p.s (p.t h)
  space : ∀ h ∈ options c, ∀ j ∈ options c, h ≠ j → c.d^3/10 ≤ |p.t h - p.t j|

/-- Everyone participates in all but ≤20 options. -/
structure Coverage (c : Clock) (win : ℕ → Finset R.Tile) : Prop where
  sub : ∀ h ∈ options c, win h ⊆ p.tiles
  many : ∀ i ∈ p.tiles, count c ≤ ({h ∈ options c | i ∈ win h}).card + 20

end Board
end

/-- Potential input pose for a step on this clock. -/
structure SetUp (R : Region) (c : Clock) (v : ℋ Node) : Prop where
  good : c.Good R
  ok : Ev v.ok
  safe : Ev (R.safeAt c.δ v.pt)
  gap : Ev (PoseGap R.rulings c.η v)
  away : Ev (Away R.rulings (c.d^8) v.pt)

structure Board.Valid (c : Clock) (x : ℝ) (p : ℋ (Board R)) : Prop where
  grid : Ev (p.Grid c)
  setup : ∀ i : ℋ R.Tile, Ev (i ∈ p.tiles) → SetUp R c (pose p.s i)
  freq : ∀ i : ℋ R.Tile, Ev (i ∈ p.tiles) →
    ∃ m ∈ Set.Icc (R.base / 2) x, K.Mag m (pose p.s i).freq

/-! ## Sorting -/

abbrev Sorter [Cur] (R : Region) := Board R → ℕ → Finset (Bin R)

namespace Sorter
section
variable [Cur]

structure Works (c : Clock) (reach : Reach) (s t : ℝ) (part : Finset (Bin R)) : Prop where
  times : ∀ b ∈ part, b.s = s ∧ b.t = t
  free : ∀ b ∈ part, ∀ i ∈ b.tiles, Away R.rulings (c.d ^ (0.2 : ℝ)) (pose s i).pt → b.free
  unique : ∀ b ∈ part, ∀ b' ∈ part, ∀ i ∈ b.tiles, i ∈ b'.tiles → b = b'
  clear : ∀ b ∈ part, ∀ i ∈ b.tiles, ∀ e j q, b.Exit c.S e i j q →
    Accepts R c.d reach e (pose s i) (pose t j)
  recovery : ∀ b ∈ part, ∀ b' ∈ part, ∀ i ∈ b.tiles, ∀ i' ∈ b'.tiles, ∀ e j q q',
    b.Exit c.S e i j q → b'.Exit c.S e i' j q' → b = b'

def domain (part : Finset (Bin R)) : Finset R.Tile :=
  part.biUnion Bin.tiles

end

structure Fit (c : Clock) (reach : ℋ Reach) (x : ℝ)
    (p : ℋ (Board R)) (sort : ℋ (Sorter R)) : Prop where
  coverage : Ev (p.Coverage c fun h => domain (sort p h))
  works : Ev (∀ h ∈ options c, Works c reach p.s (p.t h) (sort p h))
  valid : ∀ h : ℋ ℕ, Ev (h ∈ options c) → ∀ b : ℋ (Bin R), Ev (b ∈ sort p h) →
    ∃ m ∈ Set.Icc (R.base / 2) x, Bin.Valid c m b ∧
      ∀ i : ℋ R.Tile, Ev (i ∈ b.tiles) → K.Mag m (pose p.s i).freq

end Sorter

def Sorting (R : Region) (c : Clock) (reach : ℋ Reach) (x : ℝ) : Prop :=
  ∃ s : ℋ (Sorter R), ∀ p : ℋ (Board R), Board.Valid c x p → Sorter.Fit c reach x p s

/-! ## Steppers -/

section
variable [Cur]

structure Round (R : Region) (k : Shape) where
  win : ℕ → Finset R.Tile
  T : ℕ → Transfer R k

structure Round.Works (c : Clock) (reach : Reach) (B : Book R k) (x : ℝ)
    (p : Board R) (w : Round R k) : Prop where
  coverage : p.Coverage c w.win
  bound : ∀ h ∈ options c, (w.T h).Bound c.d p.s (p.t h) (w.win h)
  step : ∀ h ∈ options c, ∀ i ∈ w.win h, ∀ e f j, (w.T h).col e i f j ≠ 0 →
    Accepts R c.d reach e (pose p.s i) (pose (p.t h) j)
  clear : R = .interior → ∀ h ∈ options c, ∀ i ∈ w.win h,
    Away R.rulings (c.d ^ (0.2 : ℝ)) (pose p.s i).pt →
      ∀ f, (w.T h).body i f = price x f • B.leg ⟨p.s, i, f⟩ (p.t h)

end

structure Round.Fit (c : Clock) (reach : ℋ Reach)
    (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x : ℝ)
    (p : ℋ (Board R)) (w : ℋ (Round R k)) : Prop where
  works : Ev (w.Works c reach B x p)
  column : ∀ h : ℋ ℕ, Ev (h ∈ options c) → ∀ i : ℋ R.Tile, Ev (i ∈ w.win h) →
    ∀ m, K.Mag m (pose p.s i).freq →
      ∀ f, Transfer.Column B C x m p.s (p.t h) (w.T h) i f

abbrev Stepper [Cur] (R : Region) (k : Shape) := Board R → Round R k

def Stepper.Good (c : Clock) (reach : ℋ Reach)
    (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x : ℝ) (w : ℋ (Stepper R k)) : Prop :=
  ∀ p : ℋ (Board R), Board.Valid c x p → Round.Fit c reach B C x p (w p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
