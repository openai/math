module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Generic fiber and smooth locus

For g between models with g(generic) = generic, the generic fiber
is again a normal integral scheme with same function field upstairs;
stalks don't change. Thus when the base field of the generic fiber
is perfect, g has nonempty smooth locus.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open AlgebraicGeometry CategoryTheory BSDSpec.Moon

variable {X B P : Scheme.{0}} {k K : Type} [Field k] [Field K]
variable {η : Spec (.of k) ⟶ X} {θ : Spec (.of K) ⟶ B} {g : X ⟶ B}

private theorem flat_pre (h : NormalGeneric θ) :
    Flat θ ∧ IsPreimmersion θ := by
  have hi := fun x => (ConcreteCategory.isIso_iff_bijective _).mp (h.stalk x)
  exact ⟨Flat.of_stalkMap _ (fun x => RingHom.Flat.of_bijective (hi x)),
    (isPreimmersion_iff _).mpr ⟨⟨fun x => (hi x).2⟩, .of_subsingleton _⟩⟩

private theorem ff {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (h : f.Flat) : f.FaithfullyFlat := by
  let := f.toAlgebra
  have : Module.Flat R S := h
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)

-- Stalk injectivity by faithful flatness, as e.g. in
-- Mathlib.AlgebraicGeometry.Morphisms.Flat (epimorphism criterion).
private theorem flat_stalk (j : P ⟶ X) [Flat j] [IsPreimmersion j] (x : P) :
    IsIso (j.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(ff _ (Flat.stalkMap _ _)).injective, j.stalkMap_surjective x⟩

variable {j : P ⟶ X} {f : P ⟶ Spec (.of K)}

-- Along the pullback preimmersion j we retain embedding and stalk isos.
private theorem bc_pre (hp : IsPullback j f g θ) (h : NormalGeneric θ) :
    Topology.IsEmbedding j ∧ ∀ x, IsIso (j.stalkMap x) := by
  have : Flat j :=
    MorphismProperty.of_isPullback (P := @Flat) hp.flip (flat_pre h).1
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) hp.flip (flat_pre h).2
  exact ⟨j.isEmbedding, flat_stalk j⟩

theorem generic_fiber (hp : IsPullback j f g θ)
    (h : NormalGeneric θ) (hη : NormalGeneric η)
    {z : Spec (.of k) ⟶ P} (comm : z ≫ j = η) :
    NormalGeneric z := by
  obtain ⟨he, hi⟩ := bc_pre hp h
  have hgen : IsGenericPoint (z default) Set.univ := by
    rw [isGenericPoint_def, he.closure_eq_preimage_closure_image, Set.image_singleton,
      ← Scheme.Hom.comp_apply, comm, (hη.generic _).def, Set.preimage_univ]
  have := hη.integral
  let e (x : P) := (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  have : ∀ x : P, _root_.IsReduced (P.presheaf.stalk x) :=
    fun x => isReduced_of_injective (e x).symm (e x).symm.injective
  have : IrreducibleSpace P := (irreducibleSpace_def _).mpr hgen.isIrreducible
  have := isReduced_of_isReduced_stalk P
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced P,
    (dominant_iff_generic z _).mpr hgen, ?_, ?_⟩
  -- Same as NormalGeneric.of_open.
  · intro x
    rw [← isIso_comp_left_iff (j.stalkMap (z x)), ← Scheme.Hom.stalkMap_comp]
    subst η
    exact hη.stalk x
  · intro x
    have := hη.normal (j x)
    exact IsIntegrallyClosed.of_equiv (e x)

variable [LocallyOfFinitePresentation g] [PerfectField K]
  {s : Spec (.of k) ⟶ Spec (.of K)}

private theorem smooth_nonempty_aux (h : NormalGeneric θ)
    (hη : NormalGeneric η) (comm : η ≫ g = s ≫ θ)
    (hp : IsPullback j f g θ) :
    (g.smoothLocus : Set X).Nonempty := by
  have : LocallyOfFinitePresentation f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hp ‹_›
  obtain ⟨z, hz, _⟩ := hp.exists_lift _ _ comm
  have := (generic_fiber hp h hη hz).integral
  obtain ⟨x, hx⟩ := f.dense_smoothLocus_of_perfectField.nonempty
  have := h.stalk (f x)
  have := (bc_pre hp h).2 x
  -- Cancel isos as e.g. in Scheme.Hom.preimage_smoothLocus_eq.
  have hf := RingHom.FormallySmooth.respectsIso
  have hc : ((f ≫ θ).stalkMap x).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (hf.cancel_left_isIso (θ.stalkMap (f x)) (f.stalkMap x)).mpr hx
  rw [← hp.w, Scheme.Hom.stalkMap_comp] at hc
  exact ⟨j x, (hf.cancel_right_isIso (g.stalkMap (j x)) (j.stalkMap x)).mp hc⟩

theorem smooth_nonempty (h : NormalGeneric θ) (hη : NormalGeneric η)
    (comm : η ≫ g = s ≫ θ) : (g.smoothLocus : Set X).Nonempty :=
  smooth_nonempty_aux h hη comm (IsPullback.of_hasPullback _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
