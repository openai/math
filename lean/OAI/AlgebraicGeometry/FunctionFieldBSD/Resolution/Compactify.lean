module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Field
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Quasi-projective resolution, smooth compactification
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory Limits

variable [Available]
variable {k : Type} [Field k] [PerfectField k] (pos : 0 < ringChar k)
variable {X : Scheme.{0}} (s : X ⟶ Sp k) [IsQuasiProjective s]

include pos

/-- Smooth projective compactification of a smooth integral
quasi-projective variety. -/
public lemma smooth_compactify [IsIntegral X] [Smooth s] :
    ∃ (Y : Scheme.{0}) (i : X ⟶ Y) (p : Y ⟶ Sp k),
      IsIntegral Y ∧ Smooth p ∧ IsProjective p ∧
      IsOpenImmersion i ∧ IsDominant i ∧ i ≫ p = s := by
  obtain ⟨Z, j, t, _, _, _, e⟩ := compactify s
  obtain ⟨Y, f, i, hi, _, sm, sq⟩ := preserving pos t j s.isRegularLocalRing
  have : IsOpenImmersion i := MorphismProperty.of_isPullback sq.flip inferInstance
  exact ⟨Y, i, f ≫ t, hi, sm, inferInstance, inferInstance, i.isDominant_of_flat,
    by rw [sq.w_assoc, e, Category.id_comp]⟩

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

private lemma lift_valuation_projective {Z : Scheme.{0}} [IsIntegral Z]
    (t : Z ⟶ Sp k) [IsProjective t] (v : Sp R ⟶ Z) [IsDominant v] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ Z) (w : Sp R ⟶ Y),
      Smooth (f ≫ t) ∧ IsProjective f ∧ w ≫ f = v := by
  obtain ⟨Y, f, _, p, sm, _, U, ⟨z, hz⟩, _, iso⟩ := projective pos t
  let i := Sp.map (algebraMap R (FractionRing R))
  have : Flat i := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have := i.isDominant_of_flat
  obtain ⟨g, pb⟩ := f.lift_restrict_iso U iso (i ≫ v) (fun x => by
    rw [Subsingleton.elim x (genericPoint _), Scheme.Hom.apply_genericPoint]
    exact (genericPoint_specializes _).mem_open U.2 hz)
  let sq : ValuativeCommSq f :=
    { R := R
      K := FractionRing R
      i₁ := g
      i₂ := v
      commSq := ⟨pb.w.trans (Category.id_comp _)⟩ }
  have hf := IsProjective.isProper f
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨w, _, hw⟩ := (ValuativeCriterion.existence hf.1.1.1 sq).exists_lift
  exact ⟨Y, f, w, sm, p, hw⟩

/-- Every valuation point lifts to a smooth variety. -/
public lemma lift_valuation (v : Sp R ⟶ X) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (w : Sp R ⟶ Y),
      Smooth (f ≫ s) ∧ IsProjective f ∧ w ≫ f = v := by
  have : IsSeparated s := IsQuasiProjective.isSeparated s
  have : QuasiCompact v := QuasiCompact.of_comp v s
  have := IsQuasiProjective.of_isImmersion v.imageι
  have := integral_image v
  have := IsProjective.of_isClosedImmersion v.imageι
  have : IsQuasiProjective (v.imageι ≫ s) := by infer_instance
  obtain ⟨Z, j, t, _, _, _, e⟩ := compactify (v.imageι ≫ s)
  have := j.isDominant_of_flat
  obtain ⟨Y, f, w, _, _, hw⟩ := lift_valuation_projective pos t (v.toImage ≫ j)
  refine ⟨_, pullback.snd f j ≫ v.imageι, pullback.lift w v.toImage hw,
    ?_, inferInstance, by rw [← Category.assoc, pullback.lift_snd, v.toImage_imageι]⟩
  rw [Category.assoc, ← e, ← pullback.condition_assoc]
  infer_instance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
