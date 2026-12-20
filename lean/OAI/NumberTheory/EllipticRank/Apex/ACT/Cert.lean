module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Angular

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind

/-- Single activation problem. Inputs x,y outputs z. Output z reads sum of
products along edge projected to its sector. y the multiplier inputs (may be shared
across repetitions). -/
structure Problem (ι : Type) [Fintype ι] where
  X : Type
  Y : Type
  Z : Type
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]
  sx : X → Sector ι
  sy : Y → Sector ι
  sz : Z → Sector ι
  edge : X → Y → Z → Prop

attribute [instance] Problem.xfin Problem.yfin Problem.zfin

variable {ι : Type} [Fintype ι]

/-- Equilibrium range for propagating costs. -/
def Problem.Range (A : Problem ι) (a b : ℝ) : Prop :=
  ∀ x y z, A.edge x y z →
  ∀ p ∈ (A.sx x).cone, ∀ q ∈ (A.sy y).cone,
    p + q ∈ (A.sz z).cone → (p + q) none = 1 → q none ∈ Set.Icc a b

/-- Group inputs (for forming sums) and outputs
(with same raw polynomial before angular projection). -/
structure Grouping (A : Problem ι) where
  X : Type
  Y : Type
  Z : Type
  gx : A.X → X
  gy : A.Y → Y
  gz : A.Z → Z
  E : X → Y → Z → Prop
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]

attribute [instance] Grouping.xfin Grouping.yfin Grouping.zfin

variable {A : Problem ι}

def Grouping.Valid (G : Grouping A) : Prop :=
  ∀ x y z, A.edge x y z ↔ G.E (G.gx x) (G.gy y) (G.gz z)

def Grouping.CoverX (G : Grouping A) (g : G.X) (p : Mom ι) :=
  ∃ x, G.gx x = g ∧ p ∈ (A.sx x).cone

def Grouping.CoverY (G : Grouping A) (g : G.Y) (p : Mom ι) :=
  ∃ y, G.gy y = g ∧ p ∈ (A.sy y).cone

def Grouping.CoverZ (G : Grouping A) (g : G.Z) (p : Mom ι) :=
  ∃ z, G.gz z = g ∧ p ∈ (A.sz z).cone

namespace ACT

/-- Common parameters: slack `q`, bin width `h`, y-share `δ`, supply scale
`P` (including for the microscopic grid) and mutable `axes`. -/
structure Spec (ι : Type) where
  q : ℝ
  h : ℝ
  δ : ℝ
  P : ℝ
  axes : Finset (Option ι)

structure Spec.Valid (s : Spec ι) : Prop where
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 10^6
  h_pos : 0 < s.h
  h_le : s.h ≤ s.q
  δ_pos : 0 < s.δ
  δ_le : s.δ ≤ s.q * s.h
  P_ge : 1 / s.q ≤ s.P
  axes_card : s.axes.card ≤ 12
  axes_none : none ∈ s.axes

/-- Closed box, full widths. -/
def box (c w : Mom ι) : Set (Mom ι) := {p | ∀ k, |p k - c k| ≤ w k / 2}

/-- One rectangular product with x, y and z group labels and box geometry.
`w` are x widths; `t` controls y widths and the row requirement;
`Rx`, `Ry` bound radii on x and y; `χ` for binning; scores `fx` etc.
for selecting products. -/
structure Block (G : Grouping A) where
  I : Type -- columns
  R : Type -- rows
  J : Type -- lanes
  [ifin : Finite I]
  [rfin : Finite R]
  [jfin : Finite J]
  x : I → J → G.X
  y : R → I → G.Y
  z : R → J → G.Z
  t : ℝ
  C : J → Mom ι
  D : Mom ι
  w : Mom ι
  Rx : ℝ
  Ry : ℝ
  χ : Face ι
  fx : I → J → Mom ι → ℝ
  fy : R → I → Mom ι → ℝ
  fz : R → J → Mom ι → ℝ

attribute [instance] Block.ifin Block.rfin Block.jfin

namespace Block

variable {G : Grouping A} (B : Block G)

def wz (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then B.w k else (1+B.t) * B.w k

/-- Generous y-envelope in mutable dimensions. -/
def wy (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then 6 * B.w k / s.P else B.t * B.w k

def bx (j : B.J) := box (B.C j) B.w
def by' (s : Spec ι) := box B.D (B.wy s)
def bz (s : Spec ι) (j : B.J) := box (B.C j + B.D) (B.wz s)

/-- Claimed lower bound contribution (angular units, before loss). No multiplicity M here. -/
def claim : ℝ := Nat.card B.I * (Nat.card B.J : ℝ) * dens ι B.Rx * ∏ k : ι, B.w (some k)

/-- Block level constraints. M allows for horizontal repetition. -/
structure Valid (s : Spec ι) (M : ℝ) : Prop where
  match_edge (i r j) : G.E (B.x i j) (B.y r i) (B.z r j)
  t_pos : 0 < B.t
  t_le : B.t ≤ s.P
  w_pos (k) : 0 < B.w k
  C_none (j) : B.C j none = 1
  D_none : B.D none = s.δ
  w_none : B.w none = s.h
  Rx_pos : 0 < B.Rx
  Ry_pos : 0 < B.Ry
  radius_x : ∀ j, ∀ p ∈ B.bx j, radius p ≤ B.Rx
  radius_y : ∀ p ∈ B.by' s, radius p ≤ B.Ry
  χ_y : ∀ p ∈ B.by' s, |B.χ p - 1| ≤ s.h / 8
  vert_y : ∀ p ∈ B.by' s, |p none - s.δ| ≤ s.q * s.δ
  cover_x : ∀ i j, ∀ p ∈ B.bx j, G.CoverX (B.x i j) p
  cover_y : ∀ r i, ∀ p ∈ B.by' s, G.CoverY (B.y r i) p
  cover_z : ∀ r j, ∀ p ∈ B.bz s j, G.CoverZ (B.z r j) p
  cols : s.P ^ 200 * Nat.card B.J * M ≤ Nat.card B.I
  rows : Nonempty B.J →
    (1 - s.q) * Nat.card B.I * (1+B.t)^s.axes.card *
      (1 + (B.Ry/B.Rx)^(dim ι+1) / B.t^dim ι) ≤ Nat.card B.R
  fx_cont (i j) : Continuous (B.fx i j)
  fy_cont (r i) : Continuous (B.fy r i)
  fz_cont (r j) : Continuous (B.fz r j)
  score_eq : ∀ i r j, ∀ p ∈ B.bx j, ∀ q ∈ B.by' s, p + q ∈ B.bz s j →
    B.fx i j p + B.fy r i q = B.fz r j (p+q)

end Block

/-- Assembly of blocks. -/
structure Cert (A : Problem ι) where
  G : Grouping A
  s : Spec ι
  Key : Type
  [finite_key : Finite Key]
  B : Key → Block G

attribute [instance] Cert.finite_key

namespace Cert
variable (T : Cert A)

/-- Claimed lower bound on standalone activation. -/
def claim : ℝ :=
  (1 - 10^4 * T.s.q) * Real.log 2 * ∑ᶠ k, (T.B k).claim

/-- Inter-block compatibility of `χ` and strict score gap on nonmatches. -/
structure Valid (M : ℝ) : Prop where
  range : A.Range ((1 - T.s.q) * T.s.δ) ((1 + T.s.q) * T.s.δ)
  spec : T.s.Valid
  grouping : T.G.Valid
  block : ∀ k, (T.B k).Valid T.s M
  chi : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
      (T.B a).χ = (T.B c).χ ∧ (T.B b).χ = (T.B c).χ
  select : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
    ∀ p ∈ (T.B a).bx j, ∀ q ∈ (T.B b).by' T.s, p+q ∈ (T.B c).bz T.s j' →
    (T.B a).fx i j p + (T.B b).fy r i' q ≤ (T.B c).fz r' j' (p+q) →
      a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j'

end Cert

/-- Activation certificate. Designed to give standalone activation ≥ claim
per copy on horizontal repetition by any number of copies through M (real).
Claim in unscaled entropy units (not angular: includes log 2). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ T : Cert A, T.Valid M ∧ claim ≤ T.claim

end ACT
end OAI.NumberTheory.EllipticRank.Apex
