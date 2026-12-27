module

public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import Mathlib.RingTheory.Etale.Field

/-!
# Étale neighborhoods after algebraic closures

Return to finite-type objects. Auxiliary for the arithmetic local-system theorem.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD Common Sch
open scoped Analytic

namespace BSD.Plate.Artin

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

private lemma descend {X : Sch k} {Y : Sch K} (u : Y ⟶ X.bc (algebraMap k K))
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact Y.scheme.hom]
    [Etale u.scheme.left] :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (Z : Sch F) (v : Z ⟶ X.bc (algebraMap k F))
      (e : Z.bc (algebraMap F K) ≅ Y),
      v.bc (algebraMap F K) = e.hom ≫ u ∧ Etale v.scheme.left := by
  have : LocallyOfFiniteType (X.bc (algebraMap k K)).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc _) inferInstance
  have : LocallyOfFiniteType Y.scheme.hom := by
    rw [← Over.w u.scheme]
    infer_instance
  obtain ⟨E,_,Y₀,fp,⟨e⟩⟩ := Y.descend_finite k
  have : LocallyOfFiniteType (X.bc (algebraMap k E)).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc _) inferInstance
  have := fp.lfp
  have := fp.qc
  obtain ⟨F,hF,hEF,v,hv⟩ := exists_hom_finite
    (X := Y₀) (Y := X.bc (algebraMap k E)) (e.hom ≫ u)
  let Z := Y₀.bc (IntermediateField.inclusion hEF).toRingHom
  change Z ⟶ X.bc (algebraMap k F) at v
  change v.bc (algebraMap F K) = e.hom ≫ u at hv
  refine ⟨F,hF,Z,v,e,hv,descend_left (@Etale) (ff_field (algebraMap F K)) v ?_⟩
  rw [hv]
  change Etale (e.hom ≫ u).scheme.left
  rw [scheme_comp, Over.comp_left]
  have := (isIso_scheme_iff e.hom).mpr inferInstance
  infer_instance

omit [Algebra.IsAlgebraic k K] in
lemma etale_field [CharZero k] [FiniteDimensional k K] :
    (algebraMap k K).Etale := by
  rw [RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  exact ⟨this, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

variable {R : Type} [CommRing R] {a : k →+* R} [CharZero k]

omit [Algebra.IsAlgebraic k K] in
private lemma etale_on_chart [FiniteDimensional k K] {Z : Sch K}
    (v : Z ⟶ (spec a).bc (algebraMap k K)) [Etale v.scheme.left]
    (c : Z.AffChart) :
    (v.app c.a c.pt).1.Etale := by
  let X := spec a
  have : Etale (spMap (algebraMap k K)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr etale_field
  have : Etale (X.bcProj (algebraMap k K)) :=
    MorphismProperty.of_isPullback (X.isPullback_bc _).flip inferInstance
  let x : X.pt (c.a.comp (algebraMap k K)) := v.app c.a c.pt
  have : Etale (X.probe x) := by
    rw [← probe_bc, show x = v.app _ c.pt from rfl, probe_app]
    infer_instance
  have e : X.probe x = spMap x.val ≫ X.probe (specId a) :=
    probe_map x.val x.property (specId a)
  rw [e] at this
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (Etale.of_comp (spMap x.val) (X.probe (specId a)))

/-- Refine an étale neighborhood over an algebraic extension
by an affine neighborhood defined over a finite extension. -/
lemma refine_neighborhood (ha : a.Smooth)
    {Y : Sch K} (u : Y ⟶ (spec a).bc (algebraMap k K))
    [QuasiCompact Y.scheme.hom] [Etale u.scheme.left]
    (σ : K →+* ℂ) (y : Y.pt σ) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (S : Type) (_ : CommRing S) (a' : F →+* S) (i : R →+* S)
      (g : (spec a').pt (σ.comp (algebraMap F K)) → Y.pt σ),
      a'.Smooth ∧ i.Etale ∧ Continuous g ∧ y ∈ Set.range g ∧
      ∀ t, (u.app σ (g t)).1 = t.val.comp i := by
  have := (smooth_spec_hom _).mpr ha
  obtain ⟨F,hF,Z,v,e,hv,_⟩ := descend u
  have : Smooth ((spec a).bc (algebraMap k F)).scheme.hom :=
    MorphismProperty.of_isPullback ((spec a).isPullback_bc _) inferInstance
  have : Smooth Z.scheme.hom := by rw [← Over.w v.scheme]; infer_instance
  let τ := σ.comp (algebraMap F K)
  obtain ⟨z0,rfl⟩ := ((isIso_iff_app e.hom).mp inferInstance σ).2 y
  obtain ⟨c,hc⟩ := Z.exists_affChart_contains (f := τ) z0
  let g := e.hom.app σ ∘ c.hom.app τ
  refine ⟨F,hF,c.S,_,c.a,(v.app _ c.pt).1,g,c.smooth,etale_on_chart v c,
    (e.hom.continuous_app σ).comp (c.hom.continuous_app τ),?_,fun t => ?_⟩
  · obtain ⟨t,ht⟩ := (c.contains_iff_range _).mp hc
    exact ⟨t, congrArg (e.hom.app σ) ht⟩
  · change ((e.hom ≫ u).app σ _).val = _
    rw [← hv]
    exact congrArg (·.val) (v.naturality t.val t.property c.pt)

end BSD.Plate.Artin

end OAI.NumberTheory.BirchSwinnertonDyer
