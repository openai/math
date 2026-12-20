module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Smooth projective models of finitely generated fields
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory Limits

public lemma compactify {X B : Scheme.{0}} [IsIntegral X] (f : X ⟶ B) [IsQuasiProjective f] :
    ∃ (Z : Scheme.{0}) (j : X ⟶ Z) (p : Z ⟶ B), IsIntegral Z ∧
      IsOpenImmersion j ∧ IsProjective p ∧ j ≫ p = f := by
  obtain ⟨ι, _, g, h⟩ := IsQuasiProjective.embedding (f := f)
  let i := prod.lift f g
  have := IsProjective.of_isClosedImmersion i.imageι
  have := IsQuasiProjective.quasiCompact (f := f)
  have : QuasiCompact i := by
    have : QuasiCompact (i ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
    exact .of_comp i prod.fst
  exact ⟨_, i.toImage, i.imageι ≫ prod.fst, integral_image i,
    inferInstance, inferInstance,
    by rw [← Category.assoc, Scheme.Hom.toImage_imageι, prod.lift_fst]⟩

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]

public lemma projective_field_model :
    ∃ (X : Scheme.{0}) (s : X ⟶ Sp k) (η : Sp K ⟶ X), IsIntegral X ∧
      IsProjective s ∧ Flat η ∧ Mono η ∧ η ≫ s = Sp.map (algebraMap k K) := by
  obtain ⟨A, M, fin, loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k K).mp inferInstance
  let f := Sp.map (algebraMap k A)
  let i := Sp.map (algebraMap A K)
  have : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr fin)
  have : IsQuasiProjective f := IsQuasiProjective.of_affine f
  have : IsPreimmersion i := IsPreimmersion.of_isLocalization M
  have : Flat i := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K M))
  obtain ⟨X, j, s, hi, _, p, e⟩ := compactify f
  refine ⟨X, s, i ≫ j, hi, p, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, e]
  exact (Sp.map_comp _ _).symm

/-- Smooth projective model of a finitely generated field. -/
public lemma field_model [PerfectField k] [Available] (pos : 0 < ringChar k) :
    ∃ (X : Scheme.{0}) (s : X ⟶ Sp k) (η : Sp K ⟶ X), IsIntegral X ∧
      IsProjective s ∧ Smooth s ∧ Flat η ∧ Mono η ∧ η ≫ s = Sp.map (algebraMap k K) := by
  obtain ⟨Z, s, j, _, _, _, _, e⟩ := projective_field_model (k := k) K
  obtain ⟨X, f, η, hi, _, sm, sq⟩ :=
    preserving pos s j ((𝟙 (Sp K) : Sp K ⟶ Sp K).isRegularLocalRing)
  exact ⟨X, f ≫ s, η, hi, inferInstance, sm,
    MorphismProperty.of_isPullback sq.flip inferInstance,
    sq.mono_fst_of_mono inferInstance,
    by rw [sq.w_assoc, e, Category.id_comp]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
