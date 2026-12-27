module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Et
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Assembling finitely many finite étale morphisms

A coproduct cover, again finite étale. Including identification on analytic points.
We only need existence.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.IsFinite
open _root_.AlgebraicGeometry.IsFinite


universe u

lemma sigmaDesc {I : Type u} [Finite I] {W : I → Scheme.{u}} {X : Scheme.{u}}
    {q : ∀ i, W i ⟶ X} (h : ∀ i, IsFinite (q i)) :
    IsFinite (Sigma.desc q) := by
  let P (I : Type u) := ∀ {W : I → Scheme.{u}} {q : ∀ i, W i ⟶ X},
    (∀ i, IsFinite (q i)) → IsFinite (Sigma.desc q)
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ I h
  · intro I J e ih W q h
    apply (MorphismProperty.cancel_left_of_respectsIso (@IsFinite)
      (Sigma.reindex e W).hom _).mp
    have he : (Sigma.reindex e W).hom ≫ Sigma.desc q =
        Sigma.desc (f := W ∘ e) (fun i => q (e i)) :=
      Sigma.hom_ext _ _ fun i => by erw [Sigma.ι_reindex_hom_assoc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    rw [he]
    exact ih (fun _ => h _)
  · intro W q h
    have : IsEmpty (∐ W : Scheme) := ⟨fun x => ((sigmaMk W).symm x).1.elim⟩
    infer_instance
  · intro I _ ih W q h
    let U := W ∘ some
    let a : W none ⨿ (∐ U) ⟶ ∐ W := coprod.desc (Sigma.ι W none)
      (Sigma.desc fun i => Sigma.ι W (some i))
    let v : ∀ i, W i ⟶ W none ⨿ (∐ U)
      | none => coprod.inl
      | some i => Sigma.ι U i ≫ coprod.inr
    have : IsIso a := by
      refine ⟨Sigma.desc v,?_,?_⟩
      · apply coprod.hom_ext
        · unfold a
          rw [coprod.inl_desc_assoc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc,Category.comp_id]
        · unfold a
          rw [coprod.inr_desc_assoc,Category.comp_id]
          exact Sigma.hom_ext _ _ fun i => by
            erw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc,
              _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
      · apply Sigma.hom_ext
        rintro (_|i) <;> rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, Category.comp_id] <;> dsimp [v,a]
        · exact coprod.inl_desc ..
        · erw [Category.assoc,coprod.inr_desc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    apply (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) a _).mp
    let r : ∀ i, U i ⟶ X := fun i => q (some i)
    have hr : a ≫ Sigma.desc q = coprod.desc (q none) (Sigma.desc r) := by
      apply coprod.hom_ext
      · unfold a
        rw [coprod.inl_desc_assoc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc,coprod.inl_desc]
      · unfold a
        rw [coprod.inr_desc_assoc,coprod.inr_desc]
        exact Sigma.hom_ext _ _ fun i => by
          erw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc,_root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    have : IsFinite (Sigma.desc r) := ih (fun i => h _)
    rw [hr]
    infer_instance

end AlgebraicGeometry.IsFinite

namespace BSD.Plate.QP

open Common
open scoped Analytic

variable {k : Type} [Field k] {X : QP k}

lemma qp_of_et {A : Sch k} (p : A ⟶ X.space) (h : p.IsEtCover) :
    Smooth p.scheme.left ∧ QuasiCompact p.scheme.left ∧ QProj A := by
  have := h.finite
  have := h.etale
  refine ⟨inferInstance,inferInstance,?_⟩
  exact X.qp.of_affineHom p

/-- Pack a cover of a QP as a QP. -/
@[expose]
def wrap {A : Sch k} (p : A ⟶ X.space) (h : p.IsEtCover) : QP k :=
  X.ofSmooth p (qp_of_et p h).1 (qp_of_et p h).2.1 (qp_of_et p h).2.2

@[expose]
def wrapMap {A : Sch k} (p : A ⟶ X.space) (h : p.IsEtCover) : wrap p h ⟶ X :=
  ⟨p⟩

lemma wrapMap_cov {A : Sch k} (p : A ⟶ X.space) (h : p.IsEtCover) :
    (wrapMap p h).IsEtCover := h

/-- Lift a finite étale scheme to QP. -/
lemma liftEt {D : Scheme} (q : D ⟶ X.space.scheme.left) [IsFinite q] [Etale q] :
    ∃ (Y : QP k) (p : Y ⟶ X), p.IsEtCover ∧
      ∃ e : D ≅ Y.space.scheme.left, e.hom ≫ p.hom.scheme.left = q := by
  let A := Over.mk (q ≫ X.space.scheme.hom)
  let u : A ⟶ X.space.scheme := Over.homMk q rfl
  obtain ⟨B,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (Sch.toOver k) A
  let E : B.scheme.left ≅ D := (Over.forget _).mapIso e
  let v : B ⟶ X.space := (Sch.toOver k).preimage (e.hom ≫ u)
  have hv : v.scheme.left = E.hom ≫ q :=
    congrArg (fun a => a.left) ((Sch.toOver k).map_preimage (e.hom ≫ u))
  have cv : v.IsEtCover := by constructor <;> rw [hv] <;> infer_instance
  exact ⟨_,wrapMap v cv,wrapMap_cov v cv,E.symm,
    show E.inv ≫ v.scheme.left = q by rw [hv,E.inv_hom_id_assoc]⟩

lemma hom_of_scheme {X Y : QP k} (q : X.space.scheme.left ⟶ Y.space.scheme.left)
    (h : q ≫ Y.space.scheme.hom = X.space.scheme.hom) :
    ∃ f : X ⟶ Y, f.hom.scheme.left = q :=
  ⟨⟨(Sch.toOver k).preimage (Over.homMk q h)⟩,congrArg (fun a => a.left)
    ((Sch.toOver k).map_preimage (Over.homMk q h))⟩

variable {I : Type} [Finite I] {W : I → QP k}

lemma assemble (q : ∀ i, W i ⟶ X) (hq : ∀ i, (q i).IsEtCover) :
    ∃ (Y : QP k) (p : Y ⟶ X), p.IsEtCover ∧
      ∃ v : ∀ i, W i ⟶ Y, (∀ i, v i ≫ p = q i) ∧
        ∀ σ : k →+* ℂ, IsHomeomorph (fun w : Σ i, (W i).space.pt σ => (v w.1).hom.app σ w.2) := by
  let D i := (W i).space.scheme.left
  let r : (∐ D) ⟶ X.space.scheme.left := Sigma.desc fun i => (q i).hom.scheme.left
  have : IsFinite r := AlgebraicGeometry.IsFinite.sigmaDesc fun i => (hq i).finite
  have : Etale r := IsZariskiLocalAtSource.sigmaDesc fun i => (hq i).etale
  obtain ⟨Y,p,hp,e,he⟩ := liftEt r
  have h (i) : (Sigma.ι D i ≫ e.hom) ≫ p.hom.scheme.left = (q i).hom.scheme.left := by
    rw [Category.assoc,he]; exact _root_.CategoryTheory.Limits.Sigma.ι_comp_desc ..
  choose v hv using fun i => hom_of_scheme (X := W i) (Y := Y) (Sigma.ι D i ≫ e.hom) (by
    rw [← Over.w p.hom.scheme, ← Category.assoc,h, Over.w])
  have fac (i) : v i ≫ p = q i := by
    apply hom_ext
    apply (Sch.toOver k).map_injective
    ext1
    change ((v i).hom ≫ p.hom).scheme.left = _
    rw [Sch.scheme_comp, Over.comp_left,hv,h]
    rfl

  have op (i) : IsOpenImmersion (v i).hom.scheme.left := by
    rw [hv]
    have : IsOpenImmersion (Sigma.ι D i) := (sigmaOpenCover D).map_prop i
    exact IsOpenImmersion.comp (Sigma.ι D i) e.hom
  refine ⟨Y,p,hp,v,fac,fun σ => ?_⟩
  have emb (i) := (v i).hom.isOpenEmbedding_app σ
  refine ⟨continuous_sigma_iff.mpr fun i => (emb i).continuous,
    isOpenMap_sigma.mpr fun i => (emb i).isOpenMap, ?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ (eq : (v i).hom.app σ x = (v j).hom.app σ y)
    have es := congrArg Y.space.support eq
    rw [Sch.support_app, Sch.support_app,hv,hv,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at es
    have et := (sigmaι_eq_iff ..).mp (e.hom.isOpenEmbedding.injective es)
    obtain rfl := show i = j from congrArg Sigma.fst et
    rw [(emb i).injective eq]
  · intro y
    obtain ⟨d,hd⟩ := e.hom.surjective (Y.space.support y)
    obtain ⟨⟨i,x⟩,rfl⟩ := (sigmaMk D).surjective d
    have ht : Y.space.support y ∈ Set.range (v i).hom.scheme.left := by
      rw [hv,← hd,sigmaMk_mk]
      exact ⟨x,Scheme.Hom.comp_apply ..⟩
    obtain ⟨w,hw⟩ := (Sch.range_app_ac _ _).mpr ht
    exact ⟨⟨i,w⟩,hw⟩

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
