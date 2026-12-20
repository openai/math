module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Pair.AffineLift

/-!
# Smooth lifting on affine test schemes

For quasi-projective morphisms we give the affine nil-lifting criterion,
using a Jouanolou device.
-/

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S T : Scheme.{0}}

/-- Right lifting property with respect to surjective closed immersions
of affine schemes. -/
@[expose] public def NilLift (f : X ⟶ Y) : Prop :=
  ∀ ⦃T T' : Scheme.{0}⦄ [IsAffine T]
    (i : T' ⟶ T) [IsClosedImmersion i] [Surjective i]
    (x : T' ⟶ X) (y : T ⟶ Y), x ≫ f = i ≫ y →
    ∃ z, i ≫ z = x ∧ z ≫ f = y

private lemma nil_affine [IsAffine X] [IsAffine Y] (f : X ⟶ Y) [Smooth f] : NilLift f := by
  intro T T' _ i _ _ x y e
  have hn : RingHom.ker i.appTop.hom ≤ nilradical Γ(T, ⊤) := by
    intro a (ha : i.app _ a = 0)
    apply (Scheme.isNilpotent_iff_basicOpen_eq_bot a).mpr
    apply bot_unique
    intro t ht
    obtain ⟨u,rfl⟩ := i.surjective t
    change u ∈ i ⁻¹ᵁ T.basicOpen a at ht
    rw [Scheme.Hom.preimage_basicOpen, ha, Scheme.basicOpen_zero] at ht
    exact ht
  have hf : f.appTop.hom.Smooth := HasRingHomProperty.appTop (@Smooth) _ inferInstance
  obtain ⟨l, hl, hl'⟩ := hf.formallySmooth.lift_nil hf.finitePresentation
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2 hn
    (a := x.appTop.hom) (r := y.appTop.hom) (congrArg (fun f => f.appTop.hom) e.symm)
  let z : T ⟶ X := T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom l) ≫ X.isoSpec.inv
  have hz : z.appTop = CommRingCat.ofHom l := Spec.map_injective (by
    rw [← cancel_epi T.isoSpec.hom, Scheme.isoSpec_hom_naturality]
    simp [z])
  refine ⟨z, ext_of_isAffine ?_, ext_of_isAffine ?_⟩ <;>
    rw [Scheme.Hom.comp_appTop, hz]
  · exact congrArg CommRingCat.ofHom hl
  · exact congrArg CommRingCat.ofHom hl'

public theorem Smooth.nilLift (f : X ⟶ Y) [Smooth f] [IsQuasiProjective f] : NilLift f := by
  intro T T' _ i _ _ x y e
  have := isAffine_of_isAffineHom i
  obtain ⟨_, h⟩ := IsQuasiProjective.exists_isAmple (pullback.snd f y)
  obtain ⟨Z,p,_,_,-,hp⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.exists_space h
  obtain ⟨a,ha⟩ := hp T' (pullback.lift x i e)
  obtain ⟨b,hb,hb'⟩ := nil_affine (p ≫ pullback.snd f y) i a (𝟙 T)
    (by rw [← Category.assoc, ha, pullback.lift_snd, Category.comp_id])
  refine ⟨b ≫ p ≫ pullback.fst f y, ?_, ?_⟩
  · rw [← Category.assoc, hb, ← Category.assoc, ha, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc p,
      ← Category.assoc, hb', Category.id_comp]

private lemma NilLift.restrict {f : X ⟶ Y} (h : NilLift f)
    {x : S ⟶ X} {y : T ⟶ Y} [IsOpenImmersion x] [Mono y]
    {g : S ⟶ T} (e : g ≫ y = x ≫ f) : NilLift g := by
  intro U U' _ i _ _ s t eq
  obtain ⟨z,hz,hz'⟩ := h i (s ≫ x) (t ≫ y)
    (by rw [Category.assoc, ← e, ← Category.assoc, eq, Category.assoc])
  have sub : Set.range z ⊆ Set.range x := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨u,rfl⟩ := i.surjective u
    exact ⟨s u, by rw [← Scheme.Hom.comp_apply, ← hz]; rfl⟩
  refine ⟨IsOpenImmersion.lift x z sub, ?_, ?_⟩
  · rw [← cancel_mono x, Category.assoc, IsOpenImmersion.lift_fac, hz]
  · rw [← cancel_mono y, Category.assoc, e, ← Category.assoc, IsOpenImmersion.lift_fac, hz']

open _root_.PrimeSpectrum in
private lemma NilLift.formally {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (h : NilLift (Sp.map f)) : f.FormallySmooth := by
  apply RingHom.FormallySmooth.of_lift
  rintro D _ p hp hn r rfl
  have : IsClosedImmersion (Sp.map p) := IsClosedImmersion.spec_of_surjective _ hp
  have : Surjective (Sp.map p) := by
    constructor
    change Function.Surjective (PrimeSpectrum.comap p)
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hp,
      ← zeroLocus_pow _ (show (2 : ℕ) ≠ 0 by decide), hn]
    simp
  obtain ⟨z,hz,hz'⟩ := h (Sp.map p) (𝟙 _) (Sp.map r)
    (by rw [Category.id_comp, Sp.map_comp])
  refine ⟨Sp.pre z, ?_, ?_⟩ <;> apply Function.LeftInverse.injective Sp.pre_map
  · rw [Sp.map_comp, Sp.map_pre, hz, Sp.map_id]
  · rw [Sp.map_comp, Sp.map_pre, hz']

public theorem NilLift.smooth {f : X ⟶ Y} [LocallyOfFinitePresentation f]
    (h : NilLift f) : Smooth f := by
  constructor
  intro U hU V hV e
  let := (f.appLE _ _ e).hom.toAlgebra
  exact ⟨NilLift.formally (f.appLE _ _ e).hom
      (h.restrict (hU.SpecMap_appLE_fromSpec f hV e)),
    LocallyOfFinitePresentation.finitePresentation_appLE f hU hV e⟩

end AlgebraicGeometry
