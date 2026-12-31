module

public import OAI.NumberTheory.Langlands.AG.QC.BShort
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom
public import OAI.NumberTheory.Langlands.AG.ExactAPI
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Exact.Basic

/-!
# Operations on short exact sequences of bundles
-/

@[expose] public section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

section

variable {R : Type} [CommRing R] {M N P : ModuleCat.{0} R}
  {i : M ⟶ N} {p : N ⟶ P}

lemma sePair_module_iff : SEPair i p ↔
    Injective i.hom ∧ Function.Exact i.hom p.hom ∧ Surjective p.hom := by
  rw [← ModuleCat.mono_iff_injective, ← ModuleCat.epi_iff_surjective]
  constructor
  · intro h
    exact ⟨h.mono_f,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact, h.epi_g⟩
  · rintro ⟨hi, he, hp⟩
    have h : i ≫ p = 0 := ModuleCat.hom_ext he.linearMap_comp_eq_zero
    exact ⟨⟨h, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr he⟩, hi, hp⟩

lemma SEPair.exists_split_module [Module.Projective R P] (h : SEPair i p) :
    ∃ e : N ≃ₗ[R] M × P, i.hom = e.symm.toLinearMap ∘ₗ LinearMap.inl R M P ∧
      p.hom = LinearMap.snd R M P ∘ₗ e.toLinearMap := by
  obtain ⟨hi, he, hp⟩ := sePair_module_iff.mp h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p.hom LinearMap.id hp
  exact ⟨_, (he.splitSurjectiveEquiv hi ⟨s, hs⟩).2⟩

lemma SEPair.exists_retraction_module [Module.Projective R P] (h : SEPair i p) :
    ∃ r : N →ₗ[R] M, r ∘ₗ i.hom = LinearMap.id := by
  obtain ⟨-, he, hp⟩ := sePair_module_iff.mp h
  obtain ⟨e, he'⟩ := h.exists_split_module
  exact ⟨_, ((he.splitInjectiveEquiv hp).symm ⟨e, he'⟩).2⟩

lemma SEPair.lcomp_module [Module.Projective R P] (h : SEPair i p)
    (Q : ModuleCat.{0} R) :
    SEPair (ModuleCat.ofHom (p.hom.lcomp R Q)) (ModuleCat.ofHom (i.hom.lcomp R Q)) := by
  have := h.epi_g
  apply sePair_module_iff.mpr
  refine ⟨?_, fun g => ?_, ?_⟩
  · intro a b hab
    have : ModuleCat.ofHom a = (ModuleCat.ofHom b : P ⟶ Q) :=
      (cancel_epi p).mp (ModuleCat.hom_ext hab)
    exact congrArg ModuleCat.Hom.hom this
  · constructor
    · intro h0
      have h1 : i ≫ ModuleCat.ofHom g = 0 := ModuleCat.hom_ext h0
      exact ⟨(h.desc _ h1).hom, congrArg ModuleCat.Hom.hom (h.g_desc _ h1)⟩
    · rintro ⟨a, rfl⟩
      have hh : i ≫ p ≫ ModuleCat.ofHom a = 0 := by
        rw [← Category.assoc, h.zero, Limits.zero_comp]
      exact congrArg ModuleCat.Hom.hom hh
  · obtain ⟨r, hr⟩ := h.exists_retraction_module
    intro a
    refine ⟨a ∘ₗ r, ?_⟩
    change (a ∘ₗ r) ∘ₗ i.hom = a
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

end

namespace QC

variable {k : Type} [CommRing k] {X : Space k} {M N P Q : QC X} {i : M ⟶ N} {p : N ⟶ P}

/-- Pointwise short exact sequence without bundle hypothesis. -/
def AppSEPair (i : M ⟶ N) (p : N ⟶ P) : Prop :=
  ∀ ⦃A⦄ (x : X A), SEPair ((ev x).map i) ((ev x).map p)

lemma AppSEPair.zero (h : AppSEPair i p) : i ≫ p = 0 :=
  hom_ext fun _ x m => ConcreteCategory.congr_hom (h x).zero m

lemma AppSEPair.injective (h : AppSEPair i p) {A} (x : X A) : Injective (i.app x) :=
  (sePair_module_iff.mp (h x)).1

lemma AppSEPair.exact (h : AppSEPair i p) {A} (x : X A) :
    Function.Exact (i.app x) (p.app x) :=
  (sePair_module_iff.mp (h x)).2.1

lemma AppSEPair.surjective (h : AppSEPair i p) {A} (x : X A) : Function.Surjective (p.app x) :=
  (sePair_module_iff.mp (h x)).2.2

lemma BShort.appSEPair (h : BShort i p) : AppSEPair i p :=
  fun _ => h.ev

lemma AppSEPair.bShort (h : AppSEPair i p) (hm : M.IsBundle) (hp : P.IsBundle) :
    BShort i p := by
  refine ⟨hm, fun A x => ?_, hp, fun x => h x⟩
  have : Module.Projective A ((QC.ev x).obj P) := (hp x).projective
  obtain ⟨e, _⟩ := (h x).exists_split_module
  exact ((hm x).prod (hp x)).equiv e.symm

lemma AppSEPair.bShort_left (h : AppSEPair i p) (hn : N.IsBundle) (hp : P.IsBundle) :
    BShort i p := by
  refine ⟨fun A x => ?_, hn, hp, fun x => h x⟩
  have : Module.Projective A ((QC.ev x).obj P) := (hp x).projective
  obtain ⟨r, hr⟩ := (h x).exists_retraction_module
  exact (hn x).retract _ r hr

section
variable {M' N' P' : QC X} {i' : M' ⟶ N'} {p' : N' ⟶ P'}

lemma AppSEPair.of_iso (h : AppSEPair i p)
    (a : M ≅ M') (b : N ≅ N') (c : P ≅ P')
    (hi : a.hom ≫ i' = i ≫ b.hom) (hp : b.hom ≫ p' = p ≫ c.hom) :
    AppSEPair i' p' := by
  intro A x
  apply (h x).of_iso ((ev x).mapIso a) ((ev x).mapIso b) ((ev x).mapIso c)
  · exact congrArg (ev x).map hi
  · exact congrArg (ev x).map hp

lemma BShort.of_iso (h : BShort i p)
    (a : M ≅ M') (b : N ≅ N') (c : P ≅ P')
    (hi : a.hom ≫ i' = i ≫ b.hom) (hp : b.hom ≫ p' = p ≫ c.hom) :
    BShort i' p' :=
  (h.appSEPair.of_iso a b c hi hp).bShort
    (fun _ x => (h.left x).equiv (appEquiv a x))
    (fun _ x => (h.right x).equiv (appEquiv c x))

end

namespace BShort

lemma exists_retraction (h : BShort i p) {A} (x : X A) :
    ∃ r : N.obj x →ₗ[A] M.obj x, ∀ m, r (i.app x m) = m := by
  have : Module.Projective A ((QC.ev x).obj P) := (h.right x).projective
  obtain ⟨r, hr⟩ := (h.ev x).exists_retraction_module
  exact ⟨r, DFunLike.congr_fun hr⟩

lemma tensor (h : BShort i p) (hq : Q.IsBundle) :
    BShort (tensorHom i (𝟙 Q)) (tensorHom p (𝟙 Q)) := by
  refine ⟨h.left.tensor hq, h.mid.tensor hq, h.right.tensor hq, fun x => ?_⟩
  have := (hq x).projective
  obtain ⟨hi, he, hp⟩ := sePair_module_iff.mp (h.ev x)
  exact sePair_module_iff.mpr
    ⟨Module.Flat.rTensor_preserves_injective_linearMap _ hi,
      Module.Flat.rTensor_exact (Q.obj x) he, LinearMap.rTensor_surjective (Q.obj x) hp⟩

lemma tensor_left (h : BShort i p) (hq : Q.IsBundle) :
    BShort (tensorHom (𝟙 Q) i) (tensorHom (𝟙 Q) p) :=
  (h.tensor hq).of_iso (tensorComm ..) (tensorComm ..) (tensorComm ..)
    (tensorComm_natural ..).symm (tensorComm_natural ..).symm

lemma homObj (h : BShort i p) (hq : Q.IsBundle) :
    BShort
      (homObjMap ⟨P, h.right⟩ ⟨N, h.mid⟩ p (𝟙 Q))
      (homObjMap ⟨N, h.mid⟩ ⟨M, h.left⟩ i (𝟙 Q)) := by
  refine ⟨hq.homObj _, hq.homObj _, hq.homObj _, ?_⟩
  intro A x
  have : Module.Projective A ((QC.ev x).obj P) := (h.right x).projective
  exact (h.ev x).lcomp_module (Q.obj x)

lemma dual (h : BShort i p) :
    BShort (dualMap ⟨N, h.mid⟩ ⟨P, h.right⟩ p)
      (dualMap ⟨M, h.left⟩ ⟨N, h.mid⟩ i) :=
  h.homObj (unit_isLine X).isBundle

end BShort
end QC
end OAI.NumberTheory.Langlands.AG
