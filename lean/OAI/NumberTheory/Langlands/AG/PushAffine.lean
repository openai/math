module

public import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-! # Pushforward along affine morphisms -/

open CategoryTheory Function
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [CommRing k] {X Y : Space k}
variable {A B C : CommAlgCat.{0} k} {M : QC X}

namespace QC

open Algebra.Langlands

public lemma bijective_eval (M : QC X) (x : X A) [IsIso (ofPoint x)] :
    Bijective (fun s : M.Sec => s.eval x) := by
  let e := ofPoint x
  have h : Bijective (fun s : ((pull e).obj M).Sec => s.eval (𝟙 A)) :=
    ⟨fun _ _ g => spec_sec_ext g, fun v => ⟨specSec v, specMap_id _⟩⟩
  have t : Bijective (fun s : M.Sec => s.eval (e.app (𝟙 A))) :=
    h.comp (sec_pull_isIso (ofPoint x))
  rwa [show e.app (𝟙 A) = x from ofPoint_id x] at t

public lemma SecModel.isBC_affine {f : X ⟶ Spec A} {g : Y ⟶ Spec B}
    {u : Y ⟶ X} {φ : A ⟶ B}
    (S : SecModel f M) (T : SecModel g ((pull u).obj M))
    (sq : IsPullback u g f (Spec.map φ)) (h : IsAffine X) :
    IsBC (S.restrict T sq.w) := by
  obtain ⟨D⟩ := Param.Base.nonempty sq
  obtain ⟨C, ⟨i⟩⟩ := h
  let x : Param X := ⟨C, i.hom.app (𝟙 C)⟩
  have : IsIso (ofPoint x.pt) := by
    change IsIso (ofPoint (i.hom.app (𝟙 C)))
    rw [ofPoint_app_id]; infer_instance
  have := (D.sq x).isIso_snd_of_isIso
  let s : S.P →ₗ[A] AtBase f M x := Res.lift (S.eval x.pt)
  let t : T.P →ₗ[B] AtBase g ((pull u).obj M) (D.obj x) := Res.lift (T.eval (D.obj x).pt)
  have hs : IsBC s := IsBC.bijective_iff.mpr ((bijective_eval _ x.pt).comp S.sec.bijective)
  let e := LinearEquiv.ofBijective t ((bijective_eval ((pull u).obj M) (D.obj x).pt).comp
    T.sec.bijective)
  have : S.restrict T sq.w =
      e.symm.toLinearMap.comp ((atBaseBC sq D M x).comp s) :=
    LinearMap.ext fun p => e.eq_symm_apply.mpr
      ((S.eval_restrict T sq.w _ p).trans (S.map_eval _ (D.w x) p).symm)
  rw [this]
  exact (IsBC.bijective_iff.mpr e.symm.bijective).comp
    ((isBC_atBaseBC sq D M x).comp hs)

variable {f : X ⟶ Y} {N L : QC Y} {y : Y A} {z : Y B}
namespace SecFamily
variable (S : SecFamily f M)

public lemma isBC_affine (hf : Affine f) (φ : A ⟶ B) (h : Y.map φ y = z) :
    IsBC (S.map φ h) :=
  SecModel.isBC_affine (u := pbMap f φ h) (S.model y) (S.model z) (pbMap_sq f φ h) (hf.test _)

lemma at_compare (g : (pull f).obj N ⟶ M) (x : X A) (v : N.obj (f.app x)) :
    S.atPoint x (S.compare g _ v) = g.app x v :=
  (S.eval_compare g (𝟙 A) x (Y.map_id _).symm v).trans
    (congrArg _ (N.map_id ..))

lemma isPush_all (g : (pull f).obj N ⟶ M)
    (h : ∀ ⦃A⦄ (y : Y A), Bijective (S.compare g y)) : IsPush g := by
  intro L
  constructor
  · intro a b e; dsimp only at e
    ext A y v
    apply (h y).1
    rw [← S.compare_comp, ← S.compare_comp, e]
  · intro j
    let a {A} (y : Y A) : L.obj y →ₗ[A] N.obj y :=
      (LinearEquiv.ofBijective _ (h y)).symm.toLinearMap.comp (S.compare j y)
    have ha {A} (y : Y A) (v) :
        S.compare g y (a y v) = S.compare j y v :=
      (LinearEquiv.ofBijective _ (h y)).apply_symm_apply _
    refine ⟨Hom.mk' a (fun φ e v => (h _).1 (by
        rw [ha, ← S.map_compare g, ha, S.map_compare])), ?_⟩
    ext A x v
    change g.app x (a _ v) = j.app x v
    erw [← S.at_compare, ha, S.at_compare]

public lemma exists_all
    (bc : ∀ {A B} {y : Y A} {z} (φ : A ⟶ B) (h : Y.map φ y = z), IsBC (S.map φ h)) :
    ∃ (N : QC Y) (g : (pull f).obj N ⟶ M), IsPush g ∧
      ∀ ⦃A⦄ (y : Y A), IsPushAt g y := by
  let N := QC.mk' (@S.P) (@S.map) (@S.map_id) (@S.map_map) bc
  let g : (pull f).obj N ⟶ M :=
    Hom.mk' S.atPoint (fun φ e p => (S.map_atPoint φ e p).symm)
  have h {A} (y : Y A) : Bijective (S.compare g y) := by
    have : ⇑(S.compare g y) = id := by
      funext p
      apply S.ext
      intro B φ x e
      rw [S.eval_compare]
      exact S.eval_map φ e.symm p (𝟙 _) x (Y.map_id _).symm
    rw [this]; exact bijective_id
  exact ⟨N, g, S.isPush_all g (fun _ => h), fun _ y => (S.bijective_iff ..).mp (h y)⟩

end SecFamily

public lemma isPush_of_all (g : (pull f).obj N ⟶ M)
    (h : ∀ ⦃A⦄ (y : Y A), IsPushAt g y) : IsPush g :=
  let S : SecFamily f M := ⟨fun y => (h y).model⟩
  S.isPush_all g fun _ y => (S.bijective_iff ..).mpr (h y)

lemma exists_affine (hf : Affine f) (M : QC X) :
    ∃ (N : QC Y) (g : (pull f).obj N ⟶ M), IsPush g ∧
      ∀ ⦃A⦄ (y : Y A), IsPushAt g y := by
  obtain ⟨S⟩ := SecFamily.nonempty hf.shortOver M
  exact S.exists_all (S.isBC_affine hf)

public lemma IsPush.at_affine {g : (pull f).obj N ⟶ M} (h : IsPush g)
    (hf : Affine f) (y : Y A) : IsPushAt g y := by
  obtain ⟨L, j, hj, h'⟩ := exists_affine hf M
  obtain ⟨e, rfl⟩ := h.exists_iso hj
  unfold IsPushAt
  rw [show pushSections ((pull f).map e.hom ≫ j) y =
      pushSections j y ∘ e.hom.app y from funext (pushSections_comp j e.hom)]
  exact Bijective.comp (h' y) (e.hom.app_bijective y)

end QC

open QC
variable {f : X ⟶ Y}

public lemma Affine.hasPush (hf : Affine f) : HasPush f := by
  apply hasPush_of_exists
  intro M; obtain ⟨_, _, h, _⟩ := exists_affine hf M; exact ⟨_, _, h⟩

public lemma Affine.isIso_pullPushMap {T W : Space k} {a : W ⟶ X}
    {b : W ⟶ T} {u : T ⟶ Y} [HasPush f] [HasPush b]
    (hf : Affine f) (sq : IsPullback a b f u) (M : QC X) :
    IsIso (pullPushMap sq.toCommSq M) :=
  isIso_pullPushMap_of_isPush _ (isPush_of_all _ fun _ _ =>
    (isPushAt_pullCounit sq _).mpr ((pushCounit_isPush f M).at_affine hf _))

end OAI.NumberTheory.Langlands.AG
