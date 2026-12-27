module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx

/-!
## Orientation motif interface for catalytic layers

This describes two fixed geometric gadgets. The first is a tile (left endpoint
indexed by false, right by true). The second is a path of tiles joined into a
cycle. Each endpoint has a column of levels at points of a Euclidean frame.
Even in the path all tile endpoints are distinct.

* Stage 1 (tile). Demand: catalysts (at axis tips in each column), and one
  data cable from left to right. Supply in each move: ordinary links (vertical in a
  column, or horizontal between the two endpoints at corresponding levels),
  plus "directions" (oriented wires from left center to some off-center point
  on right). Only the last category of wires will have to be paid for in stage 2!
* Stage 2 (path). Demand: fresh catalysts and a profile of directions **uniform**
  across tiles. The path protocol will ensure it covers all the tiles' stage 1
  directional links. Exceptional paths can instead use the top profile (`none`),
  which covers every possibility (at worse pricing).
  Supply: ordinary links, now also joins: from a right endpoint to the next left,
  at corresponding levels. Final join (wraparound) is also called probe.

Both gadgets are fixed `Template`s with tiny labels (choices; even for corrections).
Both charge only for vertical links and dynamic messages (horizontals & probe);
their combined cost per tile, aside from surcharges for corrections or top profile,
is at most the catalysts' total lengths plus a very small allowance.
`Frame.Ready` below gives their full specification. Existence from a dimension
induction hypothesis is proved by `Step.motif`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


namespace Motif
open Filter

variable {k : ℕ}

abbrev Dir (k : ℕ) := Fin k × Bool

/-- Column levels. -/
inductive Level (k : ℕ)
  | center
  | inner (d : Dir k)
  | tip (d : Dir k)
deriving DecidableEq

instance : Fintype (Level k) where
  elems := insert .center ((Finset.univ.image Level.inner) ∪ Finset.univ.image Level.tip)
  complete := by rintro (_|_|_) <;> simp

export Level (center inner tip)

/-- Structural data fixed before label sizes or accuracies. -/
structure Frame (k : ℕ) where
  /-- Number of tiles in path -/
  L : ℕ
  /-- Axis radii (inner,tip) -/
  m : ℕ
  M : ℕ
  /-- Catalyst multiplicity, same in both stages -/
  r : ℕ
  /-- Profile denominator; rounding direction weights in multiples of 1/D -/
  D : ℕ
  /-- Constants for surcharges and width caps -/
  C : ℕ
  /-- Cost per tile allowances, aside from surcharges -/
  b₁ : ℝ
  b₂ : ℝ
  L_two : 2 ≤ L
  L_pow : ∃ n, L = 2^n
  r_pow : ∃ n, r = 2^n
  D_pow : ∃ n, D = 2^n
  m_pos : 0 < m
  m_lt : m < M
  Profile : Type
  [finite : Fintype Profile]
  [dec : DecidableEq Profile]
  wt : Option Profile → Dir k → ℕ
  wt_le (p i) : wt p i ≤ k*D
  wt_none (i) : wt none i = k*D
  cover {u : ℕ} {w : Dir k → ℕ} : ∑ i, w i ≤ k * (D*u) →
    ∃ p, ∀ i, w i ≤ wt (some p) i * u

attribute [instance] Frame.finite Frame.dec

instance (F : Frame k) : NeZero F.L := ⟨by have := F.L_two; omega⟩

noncomputable def Frame.pos (F : Frame k) : Level k → Plane k
  | center => 0
  | .inner (i,b) => ray F.m i b
  | .tip (i,b) => ray F.M i b

variable (F : Frame k)

@[simp] theorem pos_center : F.pos center = 0 := rfl
@[simp] theorem pos_tip (d) : F.pos (tip d) = ray F.M d.1 d.2 := rfl
@[simp] theorem pos_inner (d) : F.pos (inner d) = ray F.m d.1 d.2 := rfl

theorem pos_bound (x) : euclid (F.pos x) 0 ≤ F.M := by
  cases x
  · simp [Frame.pos]
  · simpa [Frame.pos] using F.m_lt.le
  · simp [Frame.pos]

/-! Link incidence and budgets. -/

abbrev Vert (k : ℕ) := Level k × Level k
abbrev Link (k : ℕ) := (Bool × Vert k) ⊕ Level k
abbrev CatIdx (k : ℕ) := Bool × Fin k

abbrev Party₁ (k : ℕ) := Bool × Level k
abbrev Demand₁ (k : ℕ) := CatIdx k ⊕ Unit
abbrev Supply₁ (k : ℕ) := Link k ⊕ Dir k

abbrev Party₂ (k L : ℕ) := Fin L × Party₁ k
abbrev Demand₂ (k L : ℕ) := Fin L × (CatIdx k ⊕ Dir k)
abbrev Supply₂ (k L : ℕ) := Fin L × (Link k ⊕ Level k)

def catLoc (c : CatIdx k) (b : Bool) : Party₁ k := (c.1, tip (c.2, b))

def dirLoc (d : Dir k) : Bool → Party₁ k
  | false => (false, center)
  | true => (true, inner d)

def linkLoc : Link k → Bool → Party₁ k
  | .inl (a,(x,y)), b => (a, if b then y else x)
  | .inr x, b => (b, x)

def dynamic : Link k → Bool
  | .inl _ => false
  | .inr _ => true

def dem₁ : Demand₁ k → Bool → Party₁ k
  | .inl c => catLoc c
  | .inr _ => fun b => (b,center)

def sup₁ : Supply₁ k → Bool → Party₁ k
  | .inl e => linkLoc e
  | .inr d => dirLoc d

variable {L : ℕ}

def dem₂ : Demand₂ k L → Bool → Party₂ k L
  | (j, .inl c), b => (j, catLoc c b)
  | (j, .inr d), b => (j, dirLoc d b)

variable [NeZero L]

def sup₂ : Supply₂ k L → Bool → Party₂ k L
  | (j, .inl e), b => (j, linkLoc e b)
  | (j, .inr x), false => (j, true, x)
  | (j, .inr x), true => (j+1, false, x)

def dynamic₂ : Supply₂ k L → Bool
  | (_, .inl e) => dynamic e
  | (j, .inr _) => decide (j+1 = 0)

namespace Frame

/-- Demand widths for size D⋅u. -/
def w₁ (u : ℕ) : Demand₁ k → ℕ
  | .inl _ => F.r * (F.D*u)
  | .inr _ => F.D*u

/-- Stage two demand widths for size D⋅u and path profile p. -/
def w₂ (p : Option F.Profile) (u : ℕ) : Demand₂ k F.L → ℕ
  | (_, .inl _) => F.r * (F.D*u)
  | (_, .inr d) => F.wt p d * u

noncomputable section

def length₁ (e : Link k) : ℝ :=
  euclid (F.pos (linkLoc e false).2) (F.pos (linkLoc e true).2)

def length₂ (e : Supply₂ k F.L) : ℝ :=
  euclid (F.pos (sup₂ e false).2.2) (F.pos (sup₂ e true).2.2)

/-- Stage one supply cost (directions not counted). -/
def cost₁ (w : Supply₁ k → ℕ) : ℝ :=
  ∑ e, (w (.inl e) : ℝ) * (F.length₁ e + if dynamic e then 1 else 0)

/-- Stage two supply cost. -/
def cost₂ (w : Supply₂ k F.L → ℕ) : ℝ :=
  ∑ e, (w e : ℝ) * (F.length₂ e + if dynamic₂ e then 1 else 0)

end

abbrev Tile (u : ℕ) := Template dem₁ sup₁ (F.w₁ u)
abbrev Path (p : Option F.Profile) (u : ℕ) := Template dem₂ sup₂ (F.w₂ p u)

variable (s R : ℕ)

/-- Shared guarantee: valid template with exponent bounds,
choice count ≤ 2^(size/s), structural supply width cap. -/
structure Micro {P D S : Type} [Fintype P] [Fintype S] [DecidableEq S]
    {dem : D → Bool → P} {sup : S → Bool → P} {w : D → ℕ}
    (e : ℕ) (t : Template dem sup w) : Prop where
  size : t.size = e
  valid : t.Valid R
  card : Fintype.card t.Choice ≤ 2^(e/s)
  power (j) : (t.move j).power.natAbs ≤ R^3 * e
  width (j) : ∑ l, (t.move j).width l ≤ F.C * e

structure GoodTile {u : ℕ} (t : F.Tile u) : Prop extends F.Micro s R (F.D*u) t where
  oriented (j) : ∑ d, (t.move j).width (.inr d) ≤ k * (F.D*u)
  cost (j) : F.cost₁ (t.move j).width ≤
    F.b₁ * (F.D*u : ℕ) + F.C * (∑ b, t.charge j b : ℕ)

structure GoodPath {u : ℕ} {p} (t : F.Path p u) : Prop extends F.Micro s R (F.D*u) t where
  cost (j) : F.cost₂ (t.move j).width ≤
    F.b₂ * F.L * (F.D*u : ℕ) + F.C * (∑ b, t.charge j b : ℕ) +
      (if p = none then (F.C:ℝ) * (F.D*u : ℕ) else 0)

/-- Complete existence guarantee at combined slack θ per tile.
For layer applications:

* Choose frame F first (fixing structural constants like C).
* Choose label bits divisor s as large as desired.
* Choose accuracy R₁ sufficient for the tile batch.
* Choose accuracy R₂ sufficient for path batch (can depend on exponent bound R₁³).
* Choose u a power of two large enough to work for both.
* This gives common micro-template size D⋅u.
-/
structure Ready (θ : ℝ) : Prop where
  combined : F.b₁ + F.b₂ ≤ 8 * (k : ℝ) * F.M * F.r + θ
  templates (s : ℕ) : 0 < s → ∀ᶠ R in atTop, ∀ᶠ u in atTop,
    (∃ t : F.Tile u, F.GoodTile s R t) ∧
    (∀ p, ∃ t : F.Path p u, F.GoodPath s R t)

end Frame

end Motif

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
