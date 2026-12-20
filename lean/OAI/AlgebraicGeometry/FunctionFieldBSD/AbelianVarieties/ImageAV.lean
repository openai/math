module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeRigidity
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SurjFlat
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DimCrit
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Image of an abelian variety and dimension criteria
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace AlgebraicGeometry.SFT.Hom

lemma proper_of_source {S : Scheme.{0}} {X Y : SFT S} (f : X ⟶ Y) (h : IsProper X.π) :
    IsProper f.hom := by
  have : IsProper (f.hom ≫ Y.π) := by rwa [f.over]
  exact .of_comp _ Y.π

variable {k : Type} [Field k] {X Y : SchFT k}

lemma geomInt_of_dominant [GeometricallyIntegral X.π] (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f.hom] :
    GeometricallyIntegral Y.π := by
  constructor
  intro L _ s T i p hp
  let P := pullback.snd f.hom i
  have e := (IsPullback.of_hasPullback f.hom i).paste_vert hp
  rw [f.over] at e
  have : AlgebraicGeometry.IsIntegral (pullback f.hom i) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ e
  have : Flat i := MorphismProperty.of_isPullback hp.flip inferInstance
  have : IsSchemeTheoreticallyDominant P := by unfold P; infer_instance
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨?_, IsSchemeTheoreticallyDominant.isReduced P⟩
  rw [irreducibleSpace_def, Set.top_eq_univ, ← P.denseRange.closure_range, ← Set.image_univ]
  exact (((irreducibleSpace_def _).mp inferInstance).image P P.continuous.continuousOn).closure

end AlgebraicGeometry.SFT.Hom

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A B : AGp (Sp k)}

lemma Good.flat_surj (hB : B.Good) (f : A ⟶ B) (h : Surjective f.alg.hom) :
    Flat f.alg.hom :=
  have := hB.integral_domain
  f.flat_surjective

lemma AbVar.image (hA : A.AbVar) (f : A ⟶ B) :
    ∃ (C : AGp (Sp k)) (q : A ⟶ C) (i : C ⟶ B),
      q ≫ i = f ∧ C.AbVar ∧ Surjective q.alg.hom ∧ Flat q.alg.hom ∧
        IsClosedImmersion i.alg.hom := by
  obtain ⟨C,q,i,e,dom,cl⟩ := f.factor_image
  have := hA.geomIntegral
  have := q.alg.proper_of_source hA.proper
  have surj : Surjective q.alg.hom :=
    ⟨fun x => q.alg.hom.isClosedMap.isClosed_range.closure_subset (q.alg.hom.denseRange x)⟩
  have : IsProper (q.alg.hom ≫ C.alg.π) := by rw [q.alg.over]; exact hA.proper
  have := UniversallyClosed.of_comp_surjective q.alg.hom C.alg.π
  have hC := C.abVar_iff_of_field.mpr ⟨{}, q.alg.geomInt_of_dominant⟩
  exact ⟨C,q,i,e,hC,surj,hC.flat_surj q surj,cl⟩

lemma IsKernel.lqf {S : Scheme.{0}} {K G H : AGp S} {i : K ⟶ G} {f : G ⟶ H}
    (h : IsKernel i f) (hk : LocallyQuasiFinite K.alg.π) :
    LocallyQuasiFinite f.alg.hom := by
  have pb := SFT.isPullback_hom (isPullback_alg (torsor_pb h.isPullback))
  have : LocallyQuasiFinite (fst G K).alg.hom := by
    rw [fst_alg]
    exact MorphismProperty.of_isPullback (SFT.prod_pb ..).flip hk
  refine .of_finite_preimage_singleton _ fun y => ?_
  rcases (f.alg.hom ⁻¹' {y}).eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e]; exact Set.finite_empty
  rw [← show f.alg.hom x = y from hx, ← Set.image_singleton,
    ← Scheme.image_preimage_eq_of_isPullback pb]
  exact ((fst G K).alg.hom.finite_preimage_singleton x).image _

lemma AbVar.finite_of_kernel (hA : A.AbVar) (f : A ⟶ B)
    (hf : IsFinite (kernel f).alg.π) :
    IsFinite f.alg.hom := by
  have := f.alg.proper_of_source hA.proper
  have := (isKernel_ι f).lqf inferInstance
  exact .of_isProper_of_locallyQuasiFinite _

lemma Good.isogeny_of_finite (hA : A.Good) (hB : B.Good)
    (f : A ⟶ B) (hf : IsFinite f.alg.hom) (hd : B.dim ≤ A.dim) :
    Isogeny f := by
  have := hB.integral_domain
  have hs := f.alg.hom.surjective_of_dim_finite hA.topologicalKrullDim.ge
    (hB.topologicalKrullDim.le.trans (by exact_mod_cast hd))
  exact ⟨hf, hB.flat_surj f hs, hs⟩

lemma Good.isogeny_of_surj (hA : A.Good) (hB : B.Good)
    (f : A ⟶ B) (hf : Surjective f.alg.hom) (hd : A.dim ≤ B.dim) :
    Isogeny f := by
  have := hA.integral_domain
  have := hB.integral_domain
  have h := hB.flat_surj f hf
  have := f.alg.hom.lqf_of_flat_dim B.alg.π (by
    rw [hA.topologicalKrullDim, hB.topologicalKrullDim]; exact_mod_cast hd)
  exact ⟨f.finite_of_quasiFinite,h,hf⟩

lemma Isogeny.dim {f : A ⟶ B} (hf : Isogeny f) (hA : A.Good) (hB : B.Good) :
    A.dim = B.dim := by
  obtain ⟨_,_,_⟩ := hf
  have e := f.alg.hom.dim_le_of_locallyQuasiFinite.antisymm (f.alg.hom.dim_le_of_surj B.alg.π)
  rw [hA.topologicalKrullDim, hB.topologicalKrullDim] at e
  exact_mod_cast e

end OAI.NumberTheory.Transcendence.AGp
