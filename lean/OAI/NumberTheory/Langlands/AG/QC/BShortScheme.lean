module

public import OAI.NumberTheory.Langlands.BShortKernel
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-!
# Exactness criteria for bundles

* For schemes, SES of bundles are exactly SES with bundle endpoints.
  We derive this without local tests/gluing: construct the pointwise
  kernel of a surjection to a bundle; the pointwise split sequence controls
  finite projectivity.
* Pointwise exactness can be checked on fields if already a complex
  of bundles. Does not require a scheme.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k} {M N P : QC X} {i : M ⟶ N} {p : N ⟶ P}

section

variable [IsScheme X]

lemma AppSEPair.sePair (h : AppSEPair i p) : SEPair i p :=
  .of (S := ShortComplex.mk i p h.zero)
    ((shortExact_iff_chart _).mpr fun _ x _ =>
      ⟨h.injective x, h.exact x, h.surjective x⟩)

lemma BShort.sePair (h : BShort i p) : SEPair i p :=
  h.appSEPair.sePair

lemma AppSEPair.of_sePair (h : SEPair i p) (hp : P.IsBundle) :
    AppSEPair i p := by
  have hs := (epi_iff p).mp h.epi_g
  obtain ⟨K, j, hk⟩ := hs.exists_appSEPair hp
  have := hk.mono
  have := h.mono_f
  obtain ⟨u, hu⟩ := hk.exists_lift i h.zero
  let e : K ≅ M := {
    hom := h.lift j hk.zero
    inv := u
    hom_inv_id := (cancel_mono j).mp (by rw [Category.assoc, hu, ExactPair.lift_f, Category.id_comp])
    inv_hom_id := (cancel_mono i).mp (by rw [Category.assoc, ExactPair.lift_f, hu, Category.id_comp])
  }
  exact hk.of_iso e (Iso.refl N) (Iso.refl P)
    ((h.lift_f j hk.zero).trans (Category.comp_id _).symm) (by simp)

lemma BShort.of_sePair (h : SEPair i p) (hm : M.IsBundle) (hp : P.IsBundle) :
    BShort i p :=
  (AppSEPair.of_sePair h hp).bShort hm hp

lemma BShort.of_sePair_left (h : SEPair i p) (hn : N.IsBundle) (hp : P.IsBundle) :
    BShort i p :=
  (AppSEPair.of_sePair h hp).bShort_left hn hp

end

open Space

lemma Surjective.of_field_obj (hn : N.IsFinite)
    (h : ∀ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
      Function.Surjective (i.app x)) :
    Surjective i := by
  have hall (t : X.Pt) : t ∈ surjLocus i := by
    induction t using Pt.inductionField with
    | point K x => exact (surjLocus_field i x).mpr (h x)
  exact fun _ x => (hn.surj_iff i x).mpr fun _ => hall _

lemma isIso_of_field_obj (hm : M.IsBundle) (hn : N.IsBundle)
    (h : ∀ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
      Function.Bijective (i.app x)) :
    IsIso i := by
  refine (isIso_iff_surjective_rank i hm hn).mpr
    ⟨Surjective.of_field_obj hn.isFinite (fun x => (h x).2), fun t => ?_⟩
  induction t using Pt.inductionField with
  | point K x =>
    rw [fiberRank_field, fiberRank_field]
    exact (LinearEquiv.ofBijective (i.appL x) (h x)).finrank_eq

lemma BShort.of_field (hm : M.IsBundle) (hn : N.IsBundle) (hp : P.IsBundle)
    (h0 : i ≫ p = 0)
    (h : ∀ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
      SEPair ((QC.ev x).map i) ((QC.ev x).map p)) :
    BShort i p := by
  have hs : Surjective p :=
    .of_field_obj hp.isFinite fun x => (sePair_module_iff.mp (h x)).2.2
  obtain ⟨Q, j, hj⟩ := hs.exists_bShort hn hp
  obtain ⟨u, hu⟩ := hj.appSEPair.exists_lift i h0
  have hu' : IsIso u := by
    apply isIso_of_field_obj hm hj.left
    intro K _ _ x
    have he (m) : j.app x (u.app x m) = i.app x m :=
      congrArg (·.app x m) hu
    obtain ⟨hi, hex, -⟩ := sePair_module_iff.mp (h x)
    constructor
    · intro a b hab
      apply hi
      change i.app x a = i.app x b
      rw [← he, ← he, hab]
    · intro q
      obtain ⟨m, hm⟩ := (hex _).mp ((hj.appSEPair.exact x _).mpr ⟨q, rfl⟩)
      exact ⟨m, hj.appSEPair.injective x ((he m).trans hm)⟩
  refine hj.of_iso (asIso u).symm (Iso.refl N) (Iso.refl P) ?_ (by simp)
  change inv u ≫ i = j ≫ 𝟙 N
  rw [← hu, IsIso.inv_hom_id_assoc, Category.comp_id]

lemma BShort.fiberRank (h : BShort i p) (t : X.Pt) :
    N.fiberRank t = M.fiberRank t + P.fiberRank t := by
  induction t using Pt.inductionField with
  | point K x =>
    rw [fiberRank_field, fiberRank_field, fiberRank_field]
    have : Module.Projective (CommAlgCat.of k K) ((QC.ev x).obj P) :=
      (h.right x).projective
    have : Module.Finite K (M.obj x) := (h.left x).finite
    have : Module.Finite K (P.obj x) := (h.right x).finite
    obtain ⟨e, _⟩ := (h.ev x).exists_split_module
    have he : Module.finrank K (N.obj x) = Module.finrank K (M.obj x × P.obj x) :=
      e.finrank_eq
    rw [he, Module.finrank_prod]

end OAI.NumberTheory.Langlands.AG.QC
