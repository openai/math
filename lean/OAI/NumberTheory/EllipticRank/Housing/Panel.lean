module

public import OAI.NumberTheory.EllipticRank.Housing.Bounds
public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

/-- Nominal total mass (in payload units). -/
def Stock.weight {d} (S : Stock d) (X : Set S.slot) : ℝ :=
  ∑ᶠ x, X.indicator (fun x => (S.place x).payload) x

/-- Local activation on a piece, intended X-load through its slot support. -/
@[ext] structure Piece {d} (S : Stock d) where
  xs : Set S.slot
  ys : Set S.Y
  zs : Set S.slot
  edge : S.slot → S.Y → S.slot → Prop

namespace Piece

variable {d : ℕ} {S : Stock d}

def table (P : Piece S) : S.Table := fun z x y => if P.edge x y z then 1 else 0
@[simp] theorem table_ne {P : Piece S} {z x y} :
    P.table z x y ≠ 0 ↔ P.edge x y z := by simp [table]

structure Good (P : Piece S) : Prop where
  x {x y z} : P.edge x y z → x ∈ P.xs
  y {x y z} : P.edge x y z → y ∈ P.ys
  z {x y z} : P.edge x y z → z ∈ P.zs
  tags {x y z} : P.edge x y z →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

theorem Good.gate {P : Piece S} (hp : P.Good) : Gate S P.table :=
  ⟨fun _ _ _ => by unfold table; split <;> decide, fun h => hp.tags (table_ne.mp h)⟩

def union {K : Type} (P : K → Piece S) : Piece S where
  xs := ⋃ k, (P k).xs
  ys := ⋃ k, (P k).ys
  zs := ⋃ k, (P k).zs
  edge x y z := ∃ k, (P k).edge x y z

structure Split {K : Type} (P : K → Piece S) : Prop where
  x {i j x} : x ∈ (P i).xs → x ∈ (P j).xs → i = j
  y {i j y} : y ∈ (P i).ys → y ∈ (P j).ys → i = j
  z {i j z} : z ∈ (P i).zs → z ∈ (P j).zs → i = j

end Piece

/-- Batch of matrix activation tiles. -/
structure Panel (e : Env) (S : Stock e.d) where
  I : Type -- columns
  R : Type -- rows
  J : Type -- pairs
  T : Type -- tiles
  [finI : Finite I]
  [finR : Finite R]
  [finJ : Finite J]
  [finT : Finite T]
  tile : J → T
  X : I → J → Set S.slot
  Y : R → I → T → Set S.Y
  Z : R → J → Set S.slot
  z : ℝ
  t : ℝ
  tag : Tags
  shift : Tags
  active : Tag
  w : Point e.d
  c : J → Point e.d
  b : T → Point e.d
  fx : J → Point e.d → ℝ
  fy : T → Point e.d → ℝ
  fz : J → Point e.d → ℝ

attribute [instance] Panel.finI Panel.finR Panel.finJ Panel.finT

variable {e : Env} {S : Stock e.d}

namespace Panel

variable (A : Panel e S)

abbrev Pairs (u : A.T) := {j // A.tile j = u}

def rx (j : A.J) : Rect e.d := ⟨A.c j, A.w⟩
def ry (u : A.T) : Rect e.d := ⟨A.b u, fun i => A.t * A.w i⟩

def rz (j : A.J) : Rect e.d :=
  ⟨A.c j + A.b (A.tile j), fun i => (1 + A.t) * A.w i⟩
def payload : ℝ := (∏ i, A.w i) / A.z ^ (e.d + 8)

/-- Is there a gate term connecting these three groups of slots/fuels? -/
def Touches (P : Piece S) (i : A.I) (j : A.J) (r : A.R) (i' : A.I)
    (u : A.T) (r' : A.R) (j' : A.J) : Prop :=
  ∃ x ∈ A.X i j, ∃ y ∈ A.Y r i' u, ∃ z ∈ A.Z r' j', P.edge x y z

/-- Nominal panel template. `rx ry rz` are matched boxes for momentum
addition (widths proportional to each other and to nominal levels); groups
(`X Y Z`) should cover their cores. For surviving momentum triples: generally
demand a strict score inequality, except for *matched* triples (compatible
indices), where scores add up exactly. For matched indices the gate includes
all terms. The `cols` condition limits copies sharing a tile (so sharing
fuel group); `rows` ensures sufficient aspect ratio. -/
structure Valid (P : Piece S) : Prop where
  z_lo : e.zmin ≤ A.z
  z_hi : A.z ≤ e.M
  t_lo : e.s ≤ A.t
  t_hi : A.t ≤ 10
  tag_bdd (i) : |A.tag i| ≤ e.d
  shift_bdd (i) : |A.shift i| ≤ 2 * e.d
  shift_step : |A.shift A.active| = 1
  shift_zero : A.shift 0 = 0
  w_lo (i) : 1 / e.M ≤ A.w i
  w_hi (i) : A.w i ≤ 1
  c_near (j i) : |A.c j i - A.z| ≤ 1
  b_near (u i) : |A.b u i - A.t * A.z| ≤ 1
  cols (u) : Nat.card (A.Pairs u) ≤ e.s ^ 21000 * Nat.card A.I
  rows : (1 - e.s^2) * Nat.card A.I * (1 + A.t)^8 ≤ Nat.card A.R
  room (i j) : Up e.margin (S.weight (A.X i j)) A.payload
  inside_x (i j) : A.X i j ⊆ P.xs
  inside_y (r i u) : A.Y r i u ⊆ P.ys
  inside_z (r j) : A.Z r j ⊆ P.zs
  full (x) : x ∈ P.xs → ∃ i j, x ∈ A.X i j
  interchange_x (i j) {x x' y z} :
    x ∈ A.X i j → x' ∈ A.X i j → P.edge x y z → P.edge x' y z
  interchange_y (r i u) {x y y' z} :
    y ∈ A.Y r i u → y' ∈ A.Y r i u → P.edge x y z → P.edge x y' z
  interchange_z (r j) {x y z z'} :
    z ∈ A.Z r j → z' ∈ A.Z r j → P.edge x y z → P.edge x y z'
  match_edge (i r j) {x y z} : x ∈ A.X i j → y ∈ A.Y r i (A.tile j) → z ∈ A.Z r j →
    P.edge x y z
  cover_x (i j p) : ((A.rx j).core e.margin).Mem p →
    ∃ x ∈ A.X i j, (S.place x).tag = A.tag ∧ (S.place x).box.Mem p
  cover_y (r i u p) : ((A.ry u).core e.margin).Mem p →
    ∃ y ∈ A.Y r i u, (S.brick y).active = A.active ∧
      (S.brick y).shift = A.shift ∧ (S.brick y).box.Mem p
  cover_z (r j p) : ((A.rz j).core e.margin).Mem p →
    ∃ z ∈ A.Z r j, (S.place z).tag = A.tag + A.shift ∧ (S.place z).box.Mem p
  fx_cont (j) : Continuous (A.fx j)
  fy_cont (u) : Continuous (A.fy u)
  fz_cont (j) : Continuous (A.fz j)
  score_eq (j p q) : A.fx j p + A.fy (A.tile j) q = A.fz j (p + q)
  select {i j r i' u r' j'} :
    A.Touches P i j r i' u r' j' →
    ∀ p q, ((A.rx j).core e.margin).Mem p → ((A.ry u).core e.margin).Mem q →
      ((A.rz j').core e.margin).Mem (p + q) →
      A.fx j p + A.fy u q ≤ A.fz j' (p + q) →
      i = i' ∧ r = r' ∧ j = j' ∧ A.tile j = u

end Panel

structure Pack (e : Env) (S : Stock e.d) where
  K : Type
  [fin : Finite K]
  P : K → Piece S
  split : Piece.Split P
  good (k) : (P k).Good
  A : K → Panel e S
  valid (k) : (A k).Valid (P k)

attribute [instance] Pack.fin

def Pack.out (M : Pack e S) : Piece S := Piece.union M.P

/-- The given piece can be assembled as a disjoint union of panel-valid good pieces. -/
def Piece.Packed (e : Env) {S : Stock e.d} (P : Piece S) : Prop :=
  ∃ M : Pack e S, P = M.out

end OAI.NumberTheory.EllipticRank.Housing
