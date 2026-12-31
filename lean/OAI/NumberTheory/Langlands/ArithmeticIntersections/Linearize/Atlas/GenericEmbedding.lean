module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas
public import OAI.NumberTheory.Langlands.LMS.Recognition
public import OAI.NumberTheory.Langlands.TFun.FunFlags
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.LampPP
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# From a lamp embedding to a generic LMS embedding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas

open Geometry.Langlands

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Abel D]
  [Measured D] [TensorMeasured D] {G : LMS C} [∀ A, LampOK (G A)]
  {F : TFun C D} (T : Atlas G F.wireSys) {A B : Row C}

include T in
theorem len_eq (A : Row C) : len D (F A.obj) = A.dim :=
  (WireSys.mass_ofCategory D _).symm.trans (T.mass A)

def toSb (A) : RankHom (Lamp (G A)) (Sb (F A.obj)) :=
  T.hom A

variable [LengthComplete D] [∀ A, Recognized (G A)]

def flag (x : G A) : Score2 (Sb (F A.obj)) :=
  (T.toSb A).mapScore2 (recognition _ x)

theorem flag_lamp (a : Lamp (G A)) :
    T.flag a.val = Score2.ind (T.toSb A a) := by
  rw [flag, recognition_lamp]
  exact Score2.toScore_injective ((T.toSb _).mapScore_ind a)

theorem dist_flag (x y : G A) : dist (T.flag x) (T.flag y) = √A.dim * dist x y := by
  rw [flag, flag, RankHom.dist_mapScore2, dist_recognition]
  rfl

theorem flag_act (e : A.Iso B) (x : G A) :
    (T.flag (G.act e x)).toScore = (F.iso e.toIsoA).score (T.flag x) := by
  unfold flag
  rw [RankHom.toScore_mapScore2, RankHom.toScore_mapScore2, G.recognition_act]
  apply Score.ext; funext t
  rw [RankHom.ge_mapScore, RankHom.ge_mapScore, IsoA.ge_score, RankHom.ge_mapScore]
  exact T.cut_act e _

theorem flag_sum (h : A.Same B) (x : G A) (y : G B) :
    (T.flag (G.sum h x y)).toScore =
      (F.bipIso A.obj B.obj).symm.score ((T.flag x).toScore.prod (T.flag y)) := by
  apply Score.ext; funext t
  simp only [flag, RankHom.toScore_mapScore2, IsoA.ge_score, Score.ge_prod, RankHom.ge_mapScore,
    G.ge_recognition_sum]
  exact (T.cut_sum ..).trans (F.pp_prod ..)

variable [G.Cone] [G.Pure]

theorem flag_mul (x : G A) (y : G B) :
    (T.flag (G.mul x y)).toScore =
      (F.mul A.obj B.obj).score ((T.flag x).toScore.tensor (T.flag y)) := by
  rw [← (F.mul A.obj B.obj).score_symm_score (T.flag (G.mul x y)).toScore]
  apply congrArg
  simp only [flag, RankHom.toScore_mapScore2, G.recognition_mul, IsoA.score,
    ← RankHom.comp_mapScore]
  apply IndepPair.mapScore_tensor
  intro a b
  rw [Sb.rect_eq_tensor]
  have h : T.toSb _ ((G.lampPair A B).rect a b) = (F.mul A.obj B.obj).hom.push
      ((T.toSb _ a).tensor (T.toSb _ b)) :=
    (T.cut_rect ..).trans (TFun.wireSys_rect ..)
  rw [RankHom.comp_apply, h]
  change (F.mul _ _).inv.push _ = _
  rw [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

def embedding : G.Embedding (F.flags T.len_eq) where
  toFun x := (F.toFlag T.len_eq _).symm (T.flag x)
  map_zero A := by
    apply (F.toFlag T.len_eq A).injective
    rw [OrderIso.apply_symm_apply, flag, recognition_zero, TFun.toFlag_zero]
    exact Score2.toScore_injective (T.toSb A).mapScore_zero
  map_act e x := (F.toFlag T.len_eq _).injective (Score2.toScore_injective (T.flag_act e x))
  map_sum h x y := (F.toFlag T.len_eq _).injective (Score2.toScore_injective (T.flag_sum h x y))
  map_mul x y := (F.toFlag T.len_eq _).injective (Score2.toScore_injective (T.flag_mul x y))
  map_shift x t := by
    apply (F.toFlag T.len_eq _).injective
    rw [TFun.toFlag_shift, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, flag, flag,
      recognition_shift]
    exact Score2.toScore_injective ((T.toSb _).mapScore_addConst _ _)
  dist_map {A} x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [← TFun.dist_toFlag_sq, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      T.dist_flag, mul_pow, Real.sq_sqrt A.dim_pos.le]

theorem toFlag_embedding (x : G A) :
    F.toFlag T.len_eq A (T.embedding x) = T.flag x := rfl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas
