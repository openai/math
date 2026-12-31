module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Shake
public import OAI.NumberTheory.Langlands.TFun.FunFlags
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! # Shear in flags -/

public section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] {A B : Row C}

lemma shake_pull [Rows D] (M : LMS D) (F : RowFun C D) (h : A.Same B)
    (f : Mor A.obj B.obj) (t : ℝ) :
    shake (M.pull F) h f t = shake M (F.same h) (F.map f) t := by
  let e := (F.sumIso h).symm
  have k : (F.rowIso (.shear h f)).trans e =
      e.trans (.shear _ (F.map f)) := by
    apply Row.Iso.ext
    change F.map (bip.shear f).hom ≫ₐ (F.bipIso _ _).hom =
      (F.bipIso _ _).hom ≫ₐ (bip.shear (F.map f)).hom
    simp [bip.shear, AF.bipIso_lift, bip.seq_lift, Mor.seq_add]
  let x := split M (F.same h) t
  unfold shake
  change h.sum.dim * gap (M.act e.symm x)
    (M.act (F.rowIso _) (M.act e.symm x)) = _
  rw [show h.sum.dim = _ from (F.dim _).symm.trans e.dim_eq,
    ← M.gap_act e, ← M.act_trans, ← M.act_trans (F.rowIso _), k]
  rw [M.act_trans e]; simp [← M.act_trans, x]

variable [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
attribute [local instance] Measured.rows

lemma shake_flags {X Y : Row D} (h : X.Same Y) (f : Mor X.obj Y.obj) :
    shake (LMS.flags D) h f 1 = (len D).rk f := by
  let x : LMS.Flags.Pt h.sum := split (LMS.flags D) h 1
  let y : LMS.Flags.Pt h.sum := LMS.Flags.act (.shear h f) x
  let p := axis X.obj Y.obj
  let q := (bip.shear f).hom.push p
  have hx : x.val.toScore = .ind p := by
    change ((0 : Score (Sb X.obj)).addConst 1).prod 0 = _
    apply Score.ext; funext t
    rw [Score.ge_prod, Score.ge_addConst, Score.zero_def, Score.zero_def,
      Score.ge_constant, Score.ge_constant, Score.ge_ind]
    simp only [sub_nonpos]
    by_cases h : t ≤ 0
    · simp [h, h.trans zero_le_one]
    simp [h]; split <;> [rfl; simp]
  have hy : y.val.toScore = .ind q := by
    change (bip.shear f).rankHom.mapScore x.val.toScore = _
    rw [hx, RankHom.mapScore_ind]
    rfl
  have hi : (x ⊓ y).val.toScore = .ind (p ⊓ q) := by
    change x.val.toScore ⊓ y.val.toScore = _
    apply Score.ext; funext
    rw [hx, hy, Score.ge_inf, Score.ge_ind, Score.ge_ind, Score.ge_ind]
    split_ifs <;> simp
  change _ * (rk x - rk (x ⊓ y)) = _
  rw [mul_sub, LMS.Flags.dim_rk, LMS.Flags.dim_rk, hx, hi,
    Score.mean_ind, Score.mean_ind]
  exact gap_axis f

lemma shake_model {G : LMS C} {F : TFun C D} {len_eq}
    (E : G.Embedding (F.flags len_eq)) (h : A.Same B) (f : Mor A.obj B.obj) :
    shake G h f 1 = (len D).rk (F.map f) := by
  have k : shake G h f 1 = shake (F.flags len_eq) h f 1 := by
    rw [shake, shake, ← E.gap_map, E.map_act]
    simp only [split, E.map_sum, E.map_shift, E.map_zero]
  unfold TFun.flags at k
  rw [k, shake_pull, shake_flags]
  rfl

end OAI.ArithmeticGeometry.Langlands.LAND.Local
