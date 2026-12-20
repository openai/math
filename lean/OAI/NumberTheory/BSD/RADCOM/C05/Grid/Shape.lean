module
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Face
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Orthogonality with respect to a pairing `P`: it vanishes on the tangent space. -/
abbrev Face.Ortho (F : Face) (P : HMat ℕ) : Prop := F.cost.TEq P 0

namespace C05

/-- Shape: rational two-kind region. -/
@[ext (iff := false)]
structure Shape (k : Kinds) where
  I : HMat ℕ
  nonneg : 0 ≤ I
  width : k.Width false I

namespace Shape

variable {k : Kinds} (s : Shape k)

/-- Width in the shape. -/
structure Valid (rw : Bool) (A : HMat ℕ) : Prop where
  rowLE : A.mat.RowLE s.I.mat
  width : k.Width rw A

/-- Row for wall actions. -/
structure Ray (v : QRow ℕ) : Prop where
  rowLE : v.RowLE s.I.mat
  ray : k.Ray v

/-- Grade allowed for marker action. -/
structure Allows (H : HMat ℕ) : Prop where
  rowLE : H.mat.RowLE s.I.mat
  mark : k.Mark H

/-- Wall domain. When `rw` is false, widths and thicknesses are rational.
In both cases rows for actions are rational. -/
def wall (rw : Bool) : WallDom :=
  ⟨s.Valid rw, s.Ray, WallDom.scalar rw⟩

abbrev Step (rw : Bool) (p : Wall ℤ) : Prop := (s.wall rw).Step p

/-- Dimension of region over the quaternions (equivalently for the underlying
real-matrix description over the reals). -/
abbrev dim : ℕ := s.I.mat.rank

/-- Capacity along a face. -/
abbrev cap (F : Face) (A : HMat ℕ) : ℝ := s.I.capacity F.cost A

/-- Face in this shape, with rational thickness. -/
abbrev IsFace (F : Face) : Prop := (s.wall false).IsFace F

/-- Node (point or curve). -/
structure Node (F : Face) : Prop where
  face : s.IsFace F
  le : s.dim ≤ F.card + 1

structure Point (F : Face) : Prop where
  face : s.IsFace F
  card : F.card = s.dim

structure Curve (F : Face) : Prop where
  face : s.IsFace F
  card : F.card + 1 = s.dim

/-- Large completion: a point extending F with cost dominating the width on
F-tangent space. A sufficient condition stronger than separate bounds on thicknesses. -/
structure Large (F P : Face) (A : HMat ℕ) : Prop where
  point : s.Point P
  subset : F ⊆ P
  tle : F.cost.TLe A P.cost

/-- Critical completion: a point extending F with cost equal to width on
F-tangent space. -/
structure Critical (F P : Face) (A : HMat ℕ) : Prop where
  point : s.Point P
  subset : F ⊆ P
  teq : F.cost.TEq A P.cost

/-- Region positioned for a direct sum with another.
No orthogonality required. -/
abbrev Apart (t : Shape k) : Prop :=
  Disjoint s.I.mat.rowSpace t.I.mat.rowSpace

/-- Shape supported in another. -/
abbrev Fits (t : Shape k) : Prop := s.I.mat.RowLE t.I.mat

variable {s} {F P : Face} {A : HMat ℕ}

theorem Point.node (h : s.Point F) : s.Node F :=
  ⟨h.face, h.card.ge.trans (Nat.le_succ _)⟩

theorem Curve.node (h : s.Curve F) : s.Node F := ⟨h.face, h.card.ge⟩

theorem Critical.large (h : s.Critical F P A) : s.Large F P A :=
  ⟨h.point, h.subset, h.teq.tle⟩

/-! ## Adding shapes -/

instance : Zero (Shape k) := ⟨⟨0, le_rfl, HMat.Graded.zero⟩⟩
instance : Add (Shape k) :=
  ⟨fun s t => ⟨s.I + t.I, add_nonneg s.nonneg t.nonneg, s.width.add t.width⟩⟩
instance : SMul ℕ (Shape k) :=
  ⟨fun n s => ⟨n • s.I, nsmul_nonneg s.nonneg n, s.width.nsmul n⟩⟩

@[simp] theorem I_zero : (0 : Shape k).I = 0 := rfl
@[simp] theorem I_add (s t : Shape k) : (s + t).I = s.I + t.I := rfl
@[simp] theorem I_nsmul (n : ℕ) (s : Shape k) : (n • s).I = n • s.I := rfl

theorem I_injective : Function.Injective (I : Shape k → _) := fun _ _ => Shape.ext

instance : AddCommMonoid (Shape k) :=
  I_injective.addCommMonoid I I_zero I_add (fun _ _ => I_nsmul ..)

end Shape

namespace Kinds

theorem coord_nonneg (s : Finset ℕ) : 0 ≤ HMat.diagId s := by
  apply HMat.nonneg_iff.mpr
  intro x
  rw [HMat.quad, HMat.mat_diagId, QMat.mul_assoc, QMat.tr_fintype]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [QMat.mul_apply_of_rows _ ((QMat.rows_diagId s).mul x), QMat.re_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [QMat.adj_apply, QMat.diagId_mul_apply, ite_eq_left hj,
    Quaternion.star_mul_self, Quaternion.re_coe]
  exact Quaternion.normSq_nonneg

/-- Coordinate shape. -/
def coord (k : Kinds) (s : Finset ℕ) : Shape k :=
  ⟨HMat.diagId s, coord_nonneg s, HMat.Graded.diagId s⟩

@[simp] theorem I_coord (k : Kinds) (s : Finset ℕ) : (k.coord s).I = HMat.diagId s := rfl

end Kinds
end C05
end OAI.NumberTheory.BSD.RADCOM
