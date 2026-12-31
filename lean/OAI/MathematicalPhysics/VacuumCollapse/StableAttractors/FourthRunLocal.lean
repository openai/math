module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.MacroPatch
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.SectionBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadFan
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local transfer through one bin

The splice interface for ERun: geometry (`Bin`, `Spot`), sharp estimates
(`Transfer`), then the single-bin transfer property (`Local`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## One bin of crossing data

Fixed optical patch covering the bin, and a marker (`Spot`) per input.
Two cases:
* Free propagation through a dummy interface, with clearance along each
  input ray for this entire step.
* Crossing near a line, through a true optical window.

`Exit` means an outgoing marker relates to an incoming one. Both markers
live on the host box; they use the *same* sections for all tiles in the bin.
We use exact ray correspondence between markers and tile centers.
-/

/-- Metric for propagation of markers: the host. -/
def Region.geo [Epoch] [Cur] (R : Region) := ER.tensor R.host

namespace Fourth.Run
open scoped Price
open Ep (K)

section

structure Spot where
  x : X 4
  ξ : X 3
deriving Inhabited

namespace Spot
variable [Epoch] [Cur]

/-- Optical longitudinal frequency (negative). -/
def τ (p : Spot) := p.ξ 0

/-- Position and longitudinal frequency close. -/
def Close (ε : ℝ) (p q : Spot) : Prop :=
  dist p.x q.x ≤ ε ∧ |p.τ - q.τ| ≤ ε * |p.τ|

def error : ℝ := Ep.shutter ^ (0.27 : ℝ)

/-- At some nearby strong point the marked direction would be nearly tangent,
as measured on the host box. A single internal test (see also `NearFan`). -/
def Fan (B : Deck) (p : Spot) : Prop :=
  ∃ y ∈ B.strong, dist y p.x ≤ error ∧
    ∀ i, |B.host.transverse y p.ξ i| ≤ error * |p.τ|

/-- At optical value u, traces back (or forward) to tile i at seam s. -/
structure Marks {R : Region} (B : Box) (u s : ℝ) (i : R.Tile) (p : Spot) : Prop where
  section_eq : p.x 0 = u
  neg : p.τ < 0
  trace : B.traceBack R.geo s p.x p.ξ = R.grid.phase i

/-- Recovery and steering, across this deck. -/
structure Moves (S : Scale) (B : Deck) (free spill : Bool) (p q : Spot) : Prop where
  close : Close error p q
  ratio : ‖q.ξ‖ ≤ S.val ^ (0.01 : ℝ) * ‖p.ξ‖
  turn : dist q.ξ p.ξ ≤ error * |p.τ| ∨ (free = false ∧
    ((p.Fan B ∧ q.Fan B ∧ B.ℓ ^ (-1.3199 : ℝ) ≤ |p.τ|) ∨
     (spill ∧ |p.τ| ≤ B.ℓ ^ (-1.004 : ℝ))))

end Spot

variable [Epoch]

structure Bin [Cur] (R : Region) where
  s : ℝ
  t : ℝ
  tiles : Finset R.Tile
  free : Bool
  deck : Deck
  spot : R.Tile → Spot
  rep : R.Tile

namespace Bin
variable {R : Region}

section Internal
variable [Cur] (b : Bin R)

def entry : ℝ := -3 * b.deck.w
def exit : ℝ := if b.free then b.entry else 3 * b.deck.w

/-- Positive reference frequency. -/
def M : ℝ := -(b.spot b.rep).τ

def home : X 4 := b.deck.host.y 0

def slab (d : ℝ) : Seam.Slab := R.slab d b.home

/-- Basic bin requirements. -/
structure Setup (δ d : ℝ) : Prop where
  sep : Sep d b.s b.t
  safe : R.safeAt (0.9*δ) b.home
  home : |b.home 0 - b.s| ≤ 2*d
  rep : b.rep ∈ b.tiles
  mark : ∀ i ∈ b.tiles, (b.spot i).Marks b.deck.host b.entry b.s i
  small : ∀ i ∈ b.tiles, ‖(b.spot i).x‖ ≤ d ^ (0.8 : ℝ)
  center : ∀ i ∈ b.tiles, ‖X.tail (X.tail (b.spot i).x)‖ ≤ Ep.shutter ^ (0.1 : ℝ)
  time : ∀ i ∈ b.tiles, b.deck.host.y (b.spot i).x 0 ∈ Set.Icc (b.s + d^10) (b.t - d^5)
  bin : ∀ i ∈ b.tiles, Spot.Close (Ep.shutter ^ (0.1 : ℝ)) (b.spot b.rep) (b.spot i)
  clear : b.free → ∀ i ∈ b.tiles, ∀ v ∈ Set.Icc b.s b.t,
    Away R.rulings (Ep.shutter ^ (0.2 : ℝ)) (Seam.endpt R.geo b.s (R.grid.phase i) v)

def Exit (S : Scale) (spill : Bool) (i j : R.Tile) (q : Spot) : Prop :=
  q.Marks b.deck.host b.exit b.t j ∧ Spot.Moves S b.deck b.free spill (b.spot i) q

end Internal

end Bin
end

/-!
## Transfer matrices

Specifications for finite seam-to-seam transfers. The one-bin theorem
produces `Fit`; exact bounds include zero outside the allowed marker
relation. Each column gives a single physical field traversing the step.
It can use all its outputs in checking consistency.

The matrix uses the **scaled** convention, crucially also in the norm.
This avoids exposing triangularity or off-diagonal costs in Run estimates.
-/

def level {k : Shape} (b : k.Pair) : ℕ :=
  (ofLex b).1.toNat * k.count + (ofLex b).2.val + 1

variable [Epoch]

/-- Exponent coefficient for scaling each level. -/
@[price_unfold] def surge : ℝ := Epoch.big 90000

/-- Allowed cost exponent coefficient, including for thin-slab losses. -/
@[price_unfold] def ticket : ℝ := Epoch.big 100000

abbrev Vec (k : Shape) := EuclideanSpace ℂ (Fiber k)

section Internal
variable [Cur]

abbrev Line (R : Region) (k : Shape) := R.Tile → Vec k

/-- Columns. Spill flag selects one of the two matrices. -/
structure Transfer (R : Region) (k : Shape) where
  outTiles : Finset R.Tile
  col : Bool → R.Tile → Fiber k → Line R k
  body : R.Tile → Fiber k → k.Field

variable {R : Region} {k : Shape}

/-- Positive scaling factor for a block. -/
def charge (x : ℝ) (b : k.Pair) : ℝ :=
  K.val ^ (surge * (Ep.a + x) * level b)

def price (x : ℝ) : Fiber k → ℝ
  | .inl _ => 1
  | .inr i => charge x i.1

def size (S : Finset R.Tile) (v : Line R k) : ℝ :=
  √(∑ i ∈ S, ‖v i‖ ^ 2)

/-- Current for a vector on given set of tiles. -/
def Book.curr (B : Book R k) (C : Coupler k) (x s : ℝ) (S : Finset R.Tile)
    (v : Line R k) : k.Field :=
  ∑ i ∈ S, ∑ f, (v i f) • price x f • B.J C ⟨s, i, f⟩

namespace Transfer
variable (T : Transfer R k)

def push (S : Finset R.Tile) (spill : Bool) (v : Line R k) : Line R k :=
  ∑ i ∈ S, ∑ f, (v i f) • T.col spill i f

def residual (B : Book R k) (C : Coupler k) (x s t : ℝ) (i : R.Tile) (f : Fiber k) :
    k.Field :=
  (C.op R).act (T.body i f) - price x f • B.J C ⟨s, i, f⟩ +
    ∑ spill, B.curr C x t T.outTiles (T.col spill i f)

/-- Allowed norm multiplier. -/
def rate (R : Region) (k : Shape) (s t : ℝ) (spill : Bool) : ℝ :=
  (if spill then 0 else Real.exp (k.rate R * (t - s))) + K.val ^ (-2 * spillGain)

/-- Internal specifications for a set of tiles. -/
structure Bound (d s t : ℝ) (S : Finset R.Tile) : Prop where
  out : ∀ i ∈ S, ∀ f spill j, T.col spill i f j ≠ 0 → j ∈ T.outTiles
  norm : ∀ spill v, size T.outTiles (T.push S spill v) ≤ rate R k s t spill * size S v
  support : ∀ i ∈ S, ∀ f (p : X 4), T.body i f p ≠ 0 →
    p 0 ∈ Set.Icc s (t + R.h) ∧ dist p (Atom.pt (k := k) ⟨s, i, f⟩) ≤ √d

end Transfer
end Internal

namespace Transfer

variable {R : Region} {k : Shape}

structure Column (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x m : ℝ)
    (s t : ℋ ℝ) (T : ℋ (Transfer R k)) (i : ℋ R.Tile) (f : Fiber k) : Prop where
  tame (p : ℋ (X 4)) : K.Tame p (m + ticket * Ep.a) (ticket * (Ep.a + x)) (T.body i f)
  error (p : ℋ (X 4)) (q : ℝ) :
    Ev (R = .interior ∨ R.Vac R.actual p (K.val ^ (-R.soft)) q) →
    K.Bd (q + ticket * (Ep.a + x)) (T.residual B C x s t i f p)

structure Fit (c : Clock) (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x m : ℝ)
    (b : ℋ (Bin R)) (T : ℋ (Transfer R k)) : Prop where
  bound : Ev (T.Bound c.d b.s b.t b.tiles)
  exit : Ev (∀ i ∈ b.tiles, ∀ f spill j, T.col spill i f j ≠ 0 → ∃ q, b.Exit c.S spill i j q)
  clear : Ev (R = .interior → b.free → ∀ i ∈ b.tiles, ∀ f,
    T.body i f = price x f • B.leg ⟨b.s, i, f⟩ b.t)
  ok : ∀ i : ℋ R.Tile, Ev (i ∈ b.tiles) → ∀ f, Column B C x m b.s b.t T i f

end Transfer

/-! ## Valid bins and the single-bin property -/

variable {R : Region}

/-- Bin of frequency exponent m with transverse inputs. -/
structure Bin.Valid (c : Clock) (m : ℝ) (b : ℋ (Bin R)) : Prop where
  clock : c.Good R
  stage : Deck.Stage R c.δ c.S b.free b.deck
  setup : Ev (b.Setup c.δ c.d)
  freq : K.Mag m b.M
  trans : ∀ i : ℋ R.Tile, Ev (i ∈ b.tiles) → c.D.g.Dom (b.spot i).ξ b.M

/-- The ability to transfer through any valid bin. -/
def Local (c : Clock) {k : Shape} (B : ℋ (Book R k)) (C : ℋ (Coupler k)) (x : ℝ) : Prop :=
  ∀ m ∈ Set.Icc (R.base / 2) x, ∀ b : ℋ (Bin R), Bin.Valid c m b →
    ∃ T, Transfer.Fit c B C x m b T

end Fourth.Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
