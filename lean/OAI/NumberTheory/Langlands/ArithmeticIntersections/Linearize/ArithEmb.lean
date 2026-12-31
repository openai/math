module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.LMSRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RowCyl
import OAI.NumberTheory.Langlands.LampPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RecoverCuts
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Recovering wire embeddings from generic LMS embeddings

First, on each active wire recover a rank-preserving cut map from
the map on flags (`ByScores`). Then this is compatible with sums, isos and
cylinders by compatibility of the LMS embedding. Finally this already
gives full predicate compatibility (by shears), using regularity of the
source category of rows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open scoped Ac
variable {C : Ac.{0}} [Tensor C] [Rows C] {W V : WireSys C}

structure RowMap (W V : WireSys C) where
  f (A : Row C) : BoundedLatticeHom (W.pred A.obj) (V.pred A.obj)
  rk_f (A) (p) : rk (f A p) = rk p
  iso {A B} (e : Row.Iso A B) (p) : f B (W.map e.hom p) = V.map e.hom (f A p)
  prod {A B} (s : Row.Same A B) (p q) : f s.sum (W.prod p q) = V.prod (f A p) (f B q)
  cyl (A B) (p) : f (A * B) (W.ten.cyl B.obj p) = V.ten.cyl B.obj (f A p)

variable {A B : Row C}

namespace RowMap

variable [Rows.Regular C] (m : RowMap W V)

def hom (X : C) : BoundedLatticeHom (W.pred X) (V.pred X) :=
  wireCases X (fun _ h => {
    toFun := fun _ => ⊥
    map_top' := RowCyl.pred_unique V.toPP h _ _
    map_bot' := rfl
    map_inf' := fun _ _ => (inf_idem _).symm
    map_sup' := fun _ _ => (sup_idem _).symm
  }) m.f

theorem hom_obj (A : Row C) : m.hom A.obj = m.f A := wireCases_obj ..

theorem shear (g : Mor A.obj B.obj) (p) :
    m.f (A + B) (W.map (bip.shear g).hom p) = V.map (bip.shear g).hom (m.f (A + B) p) :=
  m.iso (A := A + B) ⟨bip.shear g, .rfl⟩ p

def emb : W.Emb V where
  app := m.hom _
  app_top := map_top _
  app_bot := map_bot _
  app_inf := map_inf _
  app_sup := map_sup _
  rk_app {X} p := by
    cases X using wireCases
    · rw [RowCyl.pred_unique W.toPP ‹_› p ⊥, map_bot]
      exact V.len.bot.trans W.len.bot.symm
    rw [m.hom_obj, m.rk_f]
  app_map {X Y} g p := by
    cases X using wireCases
    · rw [RowCyl.pred_unique W.toPP ‹_› p ⊥, W.map_bot, map_bot, map_bot, V.map_bot]
    cases Y using wireCases
    · exact RowCyl.pred_unique V.toPP ‹_› _ _
    rename_i A B
    rw [m.hom_obj, m.hom_obj]
    exact W.map_nat_of_shear V.toPP g g _ _ (m.f (A + B)) (m.prod (A.same B)) (m.shear g)
      (map_bot _) (map_sup _) p
  app_pre {X Y} g q := by
    cases X using wireCases
    · exact RowCyl.pred_unique V.toPP ‹_› _ _
    cases Y using wireCases
    · rw [RowCyl.pred_unique W.toPP ‹_› q ⊤, W.pre_top, map_top, map_top, V.pre_top]
    rename_i A B
    rw [m.hom_obj, m.hom_obj]
    exact W.pre_nat_of_shear V.toPP g g _ _ (m.f (A + B)) (m.prod (A.same B)) (m.shear g)
      (map_top _) (map_inf _) q
  app_cyl Y X p := by
    cases X using wireCases
    · exact RowCyl.pred_unique V.toPP (zeroTensor ‹_› _) _ _
    cases Y using wireCases
    · exact RowCyl.pred_unique V.toPP (tensorZero _ ‹_›) _ _
    rename_i A B
    erw [m.hom_obj (A * B), m.hom_obj A]
    exact m.cyl A B p

theorem emb_obj (p : W.pred A.obj) : m.emb p = m.f A p :=
  DFunLike.congr_fun (m.hom_obj A) p

end RowMap

namespace Recover

open Langlands

variable {D E : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
  [LengthComplete D] [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
  [LengthComplete E] {F : TFun C D} {F' : TFun C E}
  {h : ∀ A : Row C, len D (F A.obj) = A.dim}
  {h' : ∀ A : Row C, len E (F' A.obj) = A.dim}
  (i : (F.flags h).Embedding (F'.flags h'))

def level (x : F.flags h A) : F.wireSys.pred A.obj :=
  (F.toFlag h A x).ge 1

theorem surj : Function.Surjective (level (F := F) (h := h) (A := A)) := by
  intro p
  change Sb (F A.obj) at p
  refine ⟨(F.toFlag h A).symm (.ind p), ?_⟩
  change (Score.ind p).ge 1 = _
  simp

theorem level_act (e : A.Iso B) (x : F.flags h A) :
    level ((F.flags h).act e x) = F.wireSys.map e.hom (level x) := by
  rw [level, F.toFlag_act, IsoA.ge_score]
  rfl

theorem level_sum (s : A.Same B) (x : F.flags h A) (y : F.flags h B) :
    level ((F.flags h).sum s x y) = F.wireSys.prod (level x) (level y) := by
  rw [level, F.toFlag_sum, IsoA.ge_score, Score.ge_prod]
  exact (F.pp_prod _ _).symm

theorem level_cyl (x : F.flags h A) (B : Row C) :
    level ((F.flags h).mul x (0 : F.flags h B)) = F.wireSys.ten.cyl B.obj (level x) := by
  rw [level, F.toFlag_mul, F.toFlag_zero, Score2.toScore_zero, IsoA.ge_score, Score.tensor,
    IndepPair.tensor_zero, RankHom.ge_mapScore]
  rfl

def scores (A : Row C) : ByScores (Sb (F A.obj)) (Sb (F' A.obj)) where
  f x := F'.toFlag h' A (i ((F.toFlag h A).symm x))
  zero := congrArg (F'.toFlag h' A) (i.map_zero A)
  inf x y := by rw [map_inf, i.map_inf, map_inf]
  sup x y := by rw [map_sup, i.map_sup, map_sup]
  add x t := by
    obtain ⟨x, rfl⟩ := (F.toFlag h A).surjective x
    rw [← F.toFlag_shift, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, i.map_shift,
      F'.toFlag_shift]
  scale x s := by
    obtain ⟨x, rfl⟩ := (F.toFlag h A).surjective x
    rw [← Score2.dilate_eq, ← F.toFlag_dilate, OrderIso.symm_apply_apply,
      OrderIso.symm_apply_apply, (i.isometry A).dilate (i.map_zero A), F'.toFlag_dilate,
      Score2.dilate_eq]
  mean x := by
    obtain ⟨x, rfl⟩ := (F.toFlag h A).surjective x
    rw [OrderIso.symm_apply_apply, F'.mean_toFlag, F.mean_toFlag, i.rk_map]

def cutMap (A : Row C) :
    BoundedLatticeHom (F.wireSys.pred A.obj) (F'.wireSys.pred A.obj) :=
  (scores i A).hom.toBoundedLatticeHom

theorem cut_level (x : F.flags h A) : cutMap i A (level x) = level (i x) :=
  (scores i A).cut_ge (F.toFlag h A x) 1

def map : RowMap F.wireSys F'.wireSys where
  f := cutMap i
  rk_f A p := (scores i A).rank p
  iso e p := by
    obtain ⟨x, rfl⟩ := surj (h := h) p
    rw [← level_act, cut_level, cut_level, i.map_act, level_act]
  prod s p q := by
    obtain ⟨x, rfl⟩ := surj (h := h) p
    obtain ⟨y, rfl⟩ := surj (h := h) q
    erw [← level_sum s, cut_level, cut_level, cut_level, i.map_sum, level_sum]
  cyl A B p := by
    obtain ⟨x, rfl⟩ := surj (h := h) p
    erw [← level_cyl, cut_level, cut_level, i.map_mul, i.map_zero, level_cyl]

theorem emb_ge [Rows.Regular C] (x : F.flags h A) (t : ℝ) :
    (map i).emb ((F.toFlag h A x).ge t) = (F'.toFlag h' A (i x)).ge t := by
  exact ((map i).emb_obj _).trans ((scores i A).cut_ge _ _)

end Recover

attribute [local instance] Measured.rows in
public theorem arithEmb [Rows.Regular C] {R S : Arith}
    [LengthComplete R.G] [LengthComplete S.G] {F : RowFun C R.B} {F' : RowFun C S.B}
    (i : (R.generic.pull F).Embedding (S.generic.pull F')) :
    ∃ e : (R.wireOver F.toTFun).Emb (S.wireOver F'.toTFun),
      ∀ {A} (x : R.generic.pull F A) (t : ℝ),
        e.app (X := A.obj) (((F.row A).toScore x).ge t) = ((F'.row A).toScore (i x)).ge t := by
  let j : ((F.toTFun.seq R.genT).flags F.dim).Embedding
      ((F'.toTFun.seq S.genT).flags F'.dim) :=
    (((LMS.flags R.G).seqPull F (R.genT.toMeasuredR R.gen_len_row)).trans i).trans
      ((LMS.flags S.G).pullSeq F' (S.genT.toMeasuredR S.gen_len_row))
  exact ⟨(Recover.map j).emb, fun x t => Recover.emb_ge j x t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
