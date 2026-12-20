module

public import OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField
public import OAI.AlgebraicGeometry.Blowup
public import OAI.AlgebraicGeometry.Blowup.LocalRings
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import OAI.RingTheory.CommonField.Ideal

/-!
# Points of a global blowup lead to algebraic blowup points

First use the isomorphism off the center to embed each stalk in the common field.
Then we have principality by the universal property, and minimality since a local
ring dominated by the stalk and also principalizing the ideal factors through this
very stalk.
-/

open OAI.RingTheory.CommonField OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}
  {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Embed a blowup stalk back into a stalk over the generic point. -/
private lemma exists_embedding (h : IsProperModel I f) (y : Y)
    {U : X.Opens} (hy : f y ∈ U) :
    ∃ (x : X) (hx : x ∈ U) (b : Y.presheaf.stalk y →+* X.presheaf.stalk x),
      Function.Injective b ∧
      ∀ a, b (f.stalkMap y (X.presheaf.germ _ _ hy a)) = X.presheaf.germ _ _ hx a := by
  have := h.integral
  have := h.iso
  let η := genericPoint Y
  have hx : f η ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr ⟨y, trivial, hy⟩
  obtain ⟨z, hz⟩ := h.dense_preimage.nonempty
  have ho : η ∈ f ⁻¹ᵁ I.support.compl :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ I.support.compl).isOpen).mpr ⟨z, trivial, hz⟩
  have : IsIso (f.stalkMap η) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap f _ ⟨η, ho⟩).hom).mp
      ((isIso_iff_isIso_stalkMap _).mp h.iso |>.2 ⟨η, ho⟩)
  let e := (asIso (f.stalkMap η)).commRingCatIsoToRingEquiv
  refine ⟨_, hx, e.symm.toRingHom.comp (algebraMap _ Y.functionField),
    e.symm.injective.comp (IsFractionRing.injective _ Y.functionField), fun a => ?_⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  erw [RingHom.comp_apply, f.germ_stalkMap_apply, Y.algebraMap_germ_eq_germToFunctionField]
  exact e.symm_apply_eq.mpr (f.germ_stalkMap_apply _ η hx a).symm

/-- A local ring dominated by a stalk and admitting a compatible map to the
scheme is no smaller than the stalk. -/
private lemma surjective_of_factor {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (y : Y) (e : Y.presheaf.stalk y ⟶ R) [IsLocalHom e.hom] (he : Function.Surjective e)
    (i : S ⟶ R) [IsLocalHom i.hom] (g : Spec S ⟶ Y)
    (comm : Spec.map i ≫ g = Spec.map e ≫ Y.fromSpecStalk y) :
    Function.Surjective i := by
  have h : g (closedPoint S) = y := by
    erw [← Spec_closedPoint (f := i), ← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply,
      Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  subst y
  have eq : Scheme.stalkClosedPointTo g ≫ i = e := by
    rw [← Spec.map_inj, ← cancel_mono (Y.fromSpecStalk _), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, comm]
  intro r
  obtain ⟨a, rfl⟩ := he r
  rw [← eq]
  exact ⟨_, rfl⟩

private lemma principal_minimal (h : IsProperModel I f) (y : Y)
    {U : X.affineOpens} (hy : f y ∈ U.1)
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (e : Y.presheaf.stalk y ≃+* R)
    (a : Γ(X, U) →+* R) (inj : Function.Injective a)
    (comm : ∀ t, e (f.stalkMap y (X.presheaf.germ _ _ hy t)) = a t) :
    ((I.ideal U).map a).IsPrincipal ∧
    ∀ (S : Type u) [CommRing S] [IsDomain S] [IsLocalRing S] (b : Γ(X, U) →+* S)
      (i : S →+* R), IsLocalHom i → i.comp b = a →
        ((I.ideal U).map b).IsPrincipal → Function.Surjective i := by
  let e' := CommRingCat.ofHom e.toRingHom
  have he : (Spec.map e' ≫ Y.fromSpecStalk y) ≫ f =
      Spec.map (CommRingCat.ofHom a) ≫ U.property.fromSpec := by
    have eq : X.presheaf.germ _ _ hy ≫ f.stalkMap y ≫ e' = CommRingCat.ofHom a := by
      ext t
      exact comm t
    erw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← U.property.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← eq]
    simp only [Spec.map_comp, Category.assoc]
  have hp := h.localLiftCriterion U ⟨_, hy⟩ a inj
  refine ⟨hp.exists_iff.mp ⟨_, he⟩, ?_⟩
  intro S _ _ _ b i hi eq principal
  subst a
  obtain ⟨g, hg⟩ := (h.localLiftCriterion U ⟨_, hy⟩ b (Function.Injective.of_comp inj)).exists_iff.mpr principal
  have : IsLocalHom e'.hom := ⟨fun x h => (isUnit_map_iff e x).mp h⟩
  have : IsLocalHom (CommRingCat.ofHom i).hom := hi
  refine surjective_of_factor y e' e.surjective (CommRingCat.ofHom i) g (hp.unique ?_ he)
  rw [Category.assoc, hg, ← Spec.map_comp_assoc]
  rfl

private lemma range_algebra {T : Type u} [CommRing T] (b : T →+* K)
    (inj : Function.Injective b) {A : Subalgebra k K} (hle : A.toSubring ≤ b.range) :
    ∃ (R : Subalgebra k K) (e : T ≃+* R), A ≤ R ∧ ∀ t, (e t : K) = b t := by
  let R : Subalgebra k K :=
    { b.range with algebraMap_mem' := fun x => hle (A.algebraMap_mem x) }
  have bij : Function.Bijective b.rangeRestrict :=
    ⟨fun _ _ h => inj (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  exact ⟨R, RingEquiv.ofBijective _ bij, hle, fun _ => rfl⟩

/-- In our common-field coordinates, the local ring at a point of a blowup is an
algebraic blowup point. -/
public lemma Realization.exists_stalkEquiv_of_blowup {ι : Type u} (D : Realization X k K ι)
    (h : IsProperModel I f) (y : Y) {i : ι} (hy : f y ∈ (D.chart i).1)
    {M : Submodule k K} (hne : M ≠ 0) (hle : M ≤ (D.coordRing i).toSubmodule)
    (heq : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) M) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (e : Y.presheaf.stalk y ≃+* R),
      IsPoint (D.coordRing i) M R ∧
      ∀ a, (e (f.stalkMap y (X.presheaf.germ _ _ hy a)) : K) = D.coordEquiv i a := by
  -- Take the image in K.
  obtain ⟨x, hx, b, hb, hb'⟩ := exists_embedding h y hy
  let g := (D.localRing x).val.toRingHom.comp ((D.stalkEquiv x).toRingHom.comp b)
  have hg : Function.Injective g := Subtype.val_injective.comp ((D.stalkEquiv x).injective.comp hb)
  have hgc (a) : g (f.stalkMap y (X.presheaf.germ _ _ hy a)) = D.coordEquiv i a := by
    simp only [g, RingHom.comp_apply, hb']
    exact D.map_germ hx a
  have hga : (D.coordRing i).toSubring ≤ g.range := by
    rintro a ha
    obtain ⟨t, ht⟩ := (D.coordEquiv i).surjective ⟨a, ha⟩
    exact ⟨_, (hgc t).trans (congrArg Subtype.val ht)⟩
  obtain ⟨R, e, hR, he⟩ := range_algebra g hg hga
  have : IsLocalRing R := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨R, this, e, ?_, fun a => (he _).trans (hgc a)⟩
  -- Apply the abstract principality/minimality argument.
  let φ {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :=
    (Subalgebra.inclusion hS).toRingHom.comp (D.coordEquiv i).toRingHom
  have hp {S : Subalgebra k K} (hS : D.coordRing i ≤ S) :
      ((I.ideal (D.chart i)).map (φ hS)).IsPrincipal ↔ Principal S M := by
    rw [← Ideal.map_map]
    change (((I.ideal (D.chart i)).map (D.coordEquiv i)).map (Subalgebra.inclusion hS)).IsPrincipal ↔ _
    rw [heq, map_ideal hS hle]
    exact ideal_isPrincipal_iff (fun _ ha => hS (hle ha))
  obtain ⟨hp₁, hp₂⟩ := principal_minimal h y hy e (φ hR)
    ((Subalgebra.inclusion_injective hR).comp (D.coordEquiv i).injective)
    (fun a => Subtype.ext ((he _).trans (hgc a)))
  refine ⟨hR, hne, (hp hR).mp hp₁, ?_⟩
  intro S _ hS hpS hs a ha
  obtain ⟨s, hs'⟩ := hp₂ S (φ hS) (Subalgebra.inclusion hs.le).toRingHom
    ⟨hs.isLocalHom.1⟩ (by ext; rfl) ((hp hS).mpr hpS) ⟨a, ha⟩
  rw [← show (s : K) = a from congrArg Subtype.val hs']
  exact s.2

end OAI.AlgebraicGeometry.Resolution.Atlas
