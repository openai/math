module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Weil.Algebra

/-!
# Restriction of affine schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

open Weil

variable {R A S T : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [CommRing T] {Y Z : Sch R} {X : Sch A}

local notation "η" => algebraMap R A


lemma res_prop_iso (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (e : Y ≅ Z) :
    P Y.scheme.hom ↔ P Z.scheme.hom := by
  have : IsIso e.hom.scheme.left := (isIso_scheme_iff _).mpr inferInstance
  rw [← Over.w e.hom.scheme, P.cancel_left_of_respectsIso]

lemma IsCover.prop {I : Type*} {W : I → Sch R} {u : ∀ i, W i ⟶ Y}
    (h : IsCover u) (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P] :
    P Y.scheme.hom ↔ ∀ i, P (W i).scheme.hom := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) h.cover]
  change (∀ i : I, P ((u i).scheme.left ≫ _)) ↔ _
  simp

attribute [local instance] BC.leftAlg
variable [Module.Free R A] [Module.Finite R A]

private lemma affine_aux (X : Sch A) [X.Aff]
    (hf : LocallyOfFinitePresentation X.scheme.hom) :
    ∃ (Y : Sch R) (u : Y.bc η ⟶ X), ResBijective u ∧ Y.Aff ∧
      LocallyOfFinitePresentation Y.scheme.hom ∧
      (Smooth X.scheme.hom → Smooth Y.scheme.hom) := by
  have : Algebra.FinitePresentation A X.Func :=
    RingHom.finitePresentation_algebraMap.mp <|
      (LocallyOfFinitePresentation.SpecMap_iff _).mp ((X.prop_func _).mp hf)
  obtain ⟨C,_,_,v,hC,hv⟩ := hasAlgRes (R := R) (A := A) (B := X.Func)
  obtain ⟨x,hx⟩ := (X.ptsEquiv _).surjective v
  obtain ⟨u,hu⟩ := exists_resApp_spec (X := X) (f := algebraMap R C) x
  refine ⟨_,u,?_, inferInstance, ?_, ?_⟩
  · intro S _ f
    let := f.toAlgebra
    let e : (spec (algebraMap R C)).pt f ≃ (C →ₐ[R] S) :=
      { toFun := fun y => { y.val with commutes' := DFunLike.congr_fun y.property }
        invFun := fun i => ⟨_,i.comp_algebraMap⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let d := (X.ptsEquiv (BC.Over R A S)).symm
    have h (i : C →ₐ[R] S) :
        resApp u (e.symm i) = d ((BC.mapAlg A i).comp v) := by
      change resApp u ((spec _).map _ i.comp_algebraMap (specId _)) = _
      rw [resApp_map, hu, ← hx]
      apply d.symm.injective
      rw [Equiv.symm_apply_apply]
      exact AlgHom.ext fun a => eval_map_apply ..
    convert! d.bijective.comp ((hv S).comp e.bijective) using 1
    funext y
    simpa using h (e y)
  · exact (prop_model_iff (@LocallyOfFinitePresentation) _ (specModel _)).mpr <|
      (LocallyOfFinitePresentation.SpecMap_iff _).mpr <|
        RingHom.finitePresentation_algebraMap.mpr hC
  · intro hX
    have : Algebra.Smooth A X.Func :=
      RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp ((X.prop_func _).mp hX))
    have := hv.formallySmooth
    exact (prop_model_iff (@Smooth) _ (specModel _)).mpr <|
      HasRingHomProperty.Spec_iff.mpr <|
        RingHom.smooth_algebraMap.mpr ⟨this,hC⟩

lemma affine_hasRes (X : Sch A) [X.Aff] [LocallyOfFinitePresentation X.scheme.hom] :
    X.HasRes R := by
  obtain ⟨_,_,h,_⟩ := affine_aux (R := R) X inferInstance
  exact h.hasRes

lemma affine_res_props (X : Sch A) [X.Aff] [LocallyOfFinitePresentation X.scheme.hom]
    [X.HasRes R] :
    (X.res R).Aff ∧ LocallyOfFinitePresentation (X.res R).scheme.hom ∧
      (Smooth X.scheme.hom → Smooth (X.res R).scheme.hom) := by
  obtain ⟨_,_,h,h₁,h₂,h₃⟩ := affine_aux (R := R) X inferInstance
  exact ⟨Aff.of_iso h.iso.symm, (res_prop_iso _ h.iso).mp h₂,
    fun hx => (res_prop_iso _ h.iso).mp (h₃ hx)⟩

instance {K : Type} [Field K] (f : R →+* K) : IsArtinianRing (BC A f) := by
  let := BC.rightAlg A f
  have : Module.Finite K (BC A f) :=
    Module.Finite.of_basis <| BC.basis (Module.Free.chooseBasis R A) f
  exact IsArtinianRing.of_finite K _

/-- Every finite subset has an affine open neighbourhood. -/
def AffineNbhd (X : Sch A) : Prop :=
  ∀ s : Set X.scheme.left, s.Finite → ∃ P : X.OpenSub, P.obj.Aff ∧ s ⊆ P.opens

private abbrev Charts (X : Sch A) :=
  {V : X.scheme.left.Opens // (OpenSub.ofOpens V).obj.Aff}

private abbrev chart (i : Charts X) := OpenSub.ofOpens i.val

private lemma AffineNbhd.family (h : X.AffineNbhd) : ResFamily R (chart (X := X)) := by
  intro K _ f x
  have : Finite (Spec (.of (BC A f))) :=
    inferInstanceAs (Finite (PrimeSpectrum (BC A f)))
  obtain ⟨P,hp,hs⟩ := h _ (Set.finite_range (X.probe x))
  exact ⟨⟨P.opens, by simpa⟩, hs⟩

instance OpenSub.lfp (P : X.OpenSub) [LocallyOfFinitePresentation X.scheme.hom] :
    LocallyOfFinitePresentation P.obj.scheme.hom := by
  rw [← Over.w P.ι.scheme]
  infer_instance

instance OpenSub.smooth (P : X.OpenSub) [Smooth X.scheme.hom] :
    Smooth P.obj.scheme.hom := by
  rw [← Over.w P.ι.scheme]
  infer_instance

private lemma aff_chart (i : Charts X) : (chart i).obj.Aff := i.property
attribute [local instance] aff_chart

variable [LocallyOfFinitePresentation X.scheme.hom]

lemma AffineNbhd.hasRes (h : X.AffineNbhd) : X.HasRes R := by
  have : ∀ i : Charts X, (chart i).obj.HasRes R := fun i => affine_hasRes _
  exact ResFamily.hasRes h.family

lemma AffineNbhd.res_props [X.HasRes R] (h : X.AffineNbhd) :
    LocallyOfFinitePresentation (X.res R).scheme.hom ∧
      (Smooth X.scheme.hom → Smooth (X.res R).scheme.hom) := by
  have : ∀ i : Charts X, (chart i).obj.HasRes R := fun i => affine_hasRes _
  have b : ResBijective (X.resEval R) := by
    intro S _ f
    have hx : resApp (f := f) (X.resEval R) = id := funext resApp_eval
    rw [hx]
    exact Function.bijective_id
  have c := ResFamily.covers h.family (X.resEval R)
  let e i := ResBijective.iso ((chart i).resBijective_locus b)
  refine ⟨(c.prop _).mpr (fun i => ?_), fun hx => (c.prop _).mpr (fun i => ?_)⟩
  · exact (res_prop_iso _ (e i)).mpr (affine_res_props _).2.1
  · exact (res_prop_iso _ (e i)).mpr ((affine_res_props _).2.2 inferInstance)

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
