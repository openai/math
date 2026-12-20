module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Carrier
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

namespace Kinds

/-- Two-kind cross matrix. -/
structure Cross (k : Kinds) (s t : Finset ℕ) (M : QMat ℕ ℕ) : Prop where
  rows : M.Rows s
  cols : M.Cols t
  graded : M.Graded (fun _ => qReal) k k

/-- Real column of one kind. -/
structure Pin (k : Kinds) (s : Finset ℕ) (b : Bool) (v : QCol ℕ) : Prop where
  rows : v.Rows s
  graded : v.Graded (fun _ => qReal) k (fun _ => b)

end Kinds

namespace Post
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {𝒞 : Sheet}

/-- Bordered matrix and multiplier. -/
@[ext]
structure Border where
  A : HMat ℕ
  C : QMat ℕ ℕ
  D : HMat ℕ
  μ : ℝ


/-- Decreasing directional first variation in width. -/
def dec [𝒞.Length] (u : Ev 𝒞.Cut) (s : Finset ℕ) (A P : HMat ℕ) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) fun h =>
    (len (u s ∅ (A - h • P)) - len (u s ∅ A)) / h

namespace Border

variable (B : Border)

/-- Valid border; no positivity or multiplier assumption. -/
structure Valid (k : Kinds) (s p : Finset ℕ) : Prop where
  A : k.Valid s true B.A
  C : k.Cross s p B.C
  D : k.Valid p true B.D

/-- Probe-space slope of the lane; used where lane width tangent-positive. -/
def slope (s : Finset ℕ) (l : Lane 𝒞) : HMat ℕ :=
  B.D - ((HMat.diagId s).tinv l.face.cost (l.offset + B.A)).pull B.C

/-- Mass of a term. -/
def mass [𝒞.Length] (s : Finset ℕ) (u : Ev 𝒞.Cut) : ℝ :=
  B.μ * len (u s ∅ B.A)

/-- Degree of a term, evaluated at probe test X. -/
def degree [𝒞.Length] (s : Finset ℕ) (u : Ev 𝒞.Cut) (X : HMat ℕ) : ℝ :=
  (X.mat * B.D.mat).tr * B.mass s u + B.μ * dec u s B.A (X.push B.C)

/-- Appending axes with probe columns Z, width w on these axes:
center width for evaluation, on old + new axes. -/
def appendWidth (Z : QMat ℕ ℕ) (w : HMat ℕ) : HMat ℕ :=
  B.A + (w + B.D.pull Z) + (2:ℝ) • (B.C * Z).herm


/-- Add a rank-one perturbation (leaving multiplier unchanged). -/
def plusCov (x y : QCol ℕ) (t : ℝ) : Border where
  A := B.A + t • x.cov
  C := B.C + t • (x * y.adj)
  D := B.D + t • y.cov
  μ := B.μ

/-- Stabilize by a spectator axis of width t. -/
def extend (e : ℕ) (x y : QCol ℕ) (t : ℝ) : Border :=
  { B.plusCov (x + QMat.unitCol e) y t with μ := B.μ / t }

end Border

@[ext] structure Stage where
  axes : Finset ℕ
  border : Border

namespace Stage

structure Valid (I : Stage) (k : Kinds) (work : Set ℕ) (p : Finset ℕ) : Prop where
  sub : ↑I.axes ⊆ work
  border : I.border.Valid k I.axes p
  pos : 0 < I.border.μ
  strict : (HMat.diagId p).Strict I.border.D

def extend (I : Stage) (e : ℕ) (x y : QCol ℕ) (t : ℝ) : Stage :=
  ⟨insert e I.axes, I.border.extend e x y t⟩

@[simp] theorem extend_axes (I : Stage) (e x y t) :
    (I.extend e x y t).axes = insert e I.axes := rfl

@[simp] theorem extend_border (I : Stage) (e x y t) :
    (I.extend e x y t).border = I.border.extend e x y t := rfl


/-- Valid stabilization step. -/
structure Step (I : Stage) (k : Kinds) (work : Set ℕ) (p : Finset ℕ)
    (e : ℕ) (x y : QCol ℕ) (t : ℝ) : Prop where
  mem : e ∈ work
  fresh : e ∉ I.axes
  left : k.Pin I.axes (k e) x
  right : k.Pin p (k e) y
  pos : 0 < t

/-- Preorder of stabilization. -/
inductive To (I : Stage) (k : Kinds) (work : Set ℕ) (p : Finset ℕ) : Stage → Prop
  | refl : To I k work p I
  | tail {J : Stage} {e x y t} :
    To I k work p J → J.Step k work p e x y t → To I k work p (J.extend e x y t)

variable {k : Kinds} {work : Set ℕ} {p : Finset ℕ} {I J K : Stage}

theorem Step.to {e x y t} (h : I.Step k work p e x y t) :
    I.To k work p (I.extend e x y t) :=
  .tail .refl h

theorem To.trans (h : I.To k work p J) (g : J.To k work p K) :
    I.To k work p K := by
  induction g with
  | refl => exact h
  | tail _ g ih => exact .tail ih g

theorem To.axes (h : I.To k work p J) : I.axes ⊆ J.axes := by
  induction h with
  | refl => exact le_rfl
  | tail _ _ ih => exact ih.trans (Finset.subset_insert ..)

end Stage

end Post
end OAI.NumberTheory.BSD.RADCOM.C05
