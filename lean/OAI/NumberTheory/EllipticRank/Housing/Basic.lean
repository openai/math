module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

/-- Center and width of a rectangle. No sign requirements here. -/
@[ext] structure Rect (d : ℕ) where
  c : Fin d → ℝ
  w : Fin d → ℝ

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Tag := Fin 6
abbrev Tags := Tag → ℝ
/-- Ballast then tags; tag zero is H. -/
abbrev Axis (d : ℕ) := Fin d ⊕ Tag

abbrev Momentum (d : ℕ) := Option (Axis d) → ℝ

namespace Rect

variable {d : ℕ}

def Mem (R : Rect d) (x : Point d) : Prop :=
  ∀ i, |x i - R.c i| ≤ R.w i / 2

def vol (R : Rect d) : ℝ := ∏ i, R.w i

def core (R : Rect d) (σ : ℝ) : Rect d :=
  ⟨R.c, fun i ↦ (1 - σ) * R.w i⟩

end Rect

/-- Numeric parameters; further scale constraints to be imposed externally.
Convention: d large; s small (e.g., exp(-d^.2)); choose radial levels in
[zmin,M]. epsilon very small even vs 1/M.
-/
structure Env where
  d : ℕ
  s : ℝ
  zmin : ℝ
  M : ℝ
  eps : ℝ

/-- Y vertical share center, essentially pinned on paths. -/
def Env.delta (e : Env) : ℝ := e.eps * e.s ^ 20

/-- Path endpoint tag trim fraction. -/
def Env.guard (e : Env) : ℝ := e.s ^ 5

/-- Fine fraction for activation certificate premises. -/
def Env.margin (e : Env) : ℝ := e.s ^ 100

/-- Radius/gap coarse marker (upper bound on e.g. cell ballast widths). -/
def Env.dust (e : Env) : ℝ := e.s ^ 1000

/-- Numeric regime sufficient for basic housing geometry. -/
structure Env.Valid (e : Env) : Prop where
  d_lo : 1000 ≤ (e.d : ℝ)
  s_pos : 0 < e.s
  s_hi : (e.d : ℝ) ^ 2 * e.s ≤ 1
  z_lo : 1 / e.s ^ 1000 ≤ e.zmin
  m_lo : e.zmin ≤ e.M
  eps_pos : 0 < e.eps
  eps_hi : e.eps * e.M ^ 10 ≤ 1

/-- Slot sector data. `z` is nominal level of each ballast coordinate;
so under validity/admissibility, in the section at vertical coordinate 1,
the Euclidean norm is close in ratio to `√d * z`. -/
@[ext] structure Cell (d : ℕ) where
  z : ℝ
  tag : Tags
  box : Rect d

/-- Multiplier sector data. Under admissibility the active shift is a signed unit;
`box` is measured per unit of active-tag travel. -/
@[ext] structure Brick (d : ℕ) where
  active : Tag
  shift : Tags
  box : Rect d

/-- Instance with H re-centered (for the two parities). -/
def Cell.withH {d} (x : Cell d) (h : ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }

structure GoodCell (e : Env) (x : Cell e.d) : Prop where
  z_lo : e.zmin ≤ x.z
  z_hi : x.z ≤ e.M
  tag_bdd (i) : |x.tag i| ≤ e.d
  near (i) : |x.box.c i - x.z| ≤ e.dust
  lo (i) : 1 / e.M ≤ x.box.w i
  hi (i) : x.box.w i ≤ e.dust

structure GoodBrick (e : Env) (b : Brick e.d) : Prop where
  step : |b.shift b.active| = 1
  shift_bdd (i) : |b.shift i| ≤ 2 * e.d
  far (i) : |b.box.c i| ≤ e.M
  lo (i) : 1 / e.M ≤ b.box.w i
  hi (i) : b.box.w i ≤ e.dust

/-- Homogeneous cell condition; trims tags by fraction `t` when requested. -/
structure CellCone (e : Env) (x : Cell e.d)
    (v : Momentum e.d) (t : ℝ := 0) : Prop where
  r0 : 0 ≤ v none
  tags (i) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)

def Brick.travel {d} (b : Brick d) (v : Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active

/-- Homogeneous brick condition keyed to the signed active coordinate.
Inactive-tag errors are much smaller than tag widths. -/
structure BrickCone (e : Env) (b : Brick e.d) (v : Momentum e.d) :
    Prop where
  travel_nonneg : 0 ≤ b.travel v
  vertical :
    |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i) : |v (some (.inr i)) - b.travel v * b.shift i| ≤
    b.travel v * e.eps * e.s ^ 10
  ball (i) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤
    b.travel v * (b.box.w i / 2)

/-- Payload up to a common mass normalization, per nominal
volume times nominal density. -/
def Cell.payload {d} (x : Cell d) : ℝ :=
  x.box.vol / x.z ^ (d + 8)

/-- One whole primitive stack. Slots have color; cell depends only on color.
No model-mass normalization included. -/
structure Stock (d : ℕ) where
  C : Type
  [cfin : Finite C]
  cell : C → Cell d
  Y : Type
  [yfin : Finite Y]
  brick : Y → Brick d
  slot : Type
  [sfin : Finite slot]
  color : slot → C

attribute [instance] Stock.cfin Stock.yfin Stock.sfin

def Stock.place {d} (S : Stock d) (i : S.slot) : Cell d := S.cell (S.color i)

/-- Basic admissibility; counts deliberately capped **without** tag-width
losses. -/
structure Fits (e : Env) (S : Stock e.d) : Prop where
  cells (c) : GoodCell e (S.cell c)
  bricks (y) : GoodBrick e (S.brick y)
  tag_h (c) : (S.cell c).tag 0 = 0
  shift_h (y) : (S.brick y).shift 0 = 0
  inhabited : Nonempty S.slot
  count_cell : Nat.card S.C ≤ e.M
  count_brick : Nat.card S.Y ≤ e.M
  count_slot : Nat.card S.slot ≤ e.M

abbrev Stock.Table {d} (S : Stock d) := S.slot → S.slot → S.Y → ℤ

/-- Trit gate, shape `z x y` (target slot, source slot, fuel label).
Support restriction by exact tag centers. -/
structure Gate {d} (S : Stock d) (G : S.Table) : Prop where
  trit (z x y) : |G z x y| ≤ 1
  tags {z x y} : G z x y ≠ 0 →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

end OAI.NumberTheory.EllipticRank.Housing
