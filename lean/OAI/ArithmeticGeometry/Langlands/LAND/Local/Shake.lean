module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.ScoreProd
import OAI.NumberTheory.Langlands.Sb.ShearProd

/-! # Shear test for arrow rank -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open scoped Ac

section

variable {C : Ac} [Abel C] {X Y : C}

def axis (X Y : C) : Sb (bip X Y) := (⊤ : Sb X).prod (⊥ : Sb Y)

lemma gap_axis [Measured C] (f : Mor X Y) :
    gap (axis X Y) ((bip.shear f).hom.push (axis X Y)) = (len C).rk f := by
  unfold gap axis
  rw [inf_comm, Sb.push_shear_prod_inf, top_inf_eq, Mor.pull_bot,
    Sb.rk_prod, Sb.rk_prod, add_sub_add_right_eq_sub, Sb.rk_top]
  exact (sub_eq_iff_eq_add'.mpr ((len C).ker_add_rk f).symm)

end

variable {C : Ac} [Tensor C] [Rows C]
  (S : LMS C) {A B : Row C} (h : A.Same B)

def split (t : ℝ) : S h.sum := S.sum h (shift 0 t) 0

def shake (f : Mor A.obj B.obj) (t : ℝ) : ℝ :=
  h.sum.dim * gap (split S h t) (S.act (.shear h f) (split S h t))

end OAI.ArithmeticGeometry.Langlands.LAND.Local
