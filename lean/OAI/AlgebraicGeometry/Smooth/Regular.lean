module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic
import OAI.RingTheory.LocalAlgebra.RegularSmooth

/-!
# Smoothness and regularity of stalks

Identify the stalk on the spectrum of a field with the field itself. For a
scheme locally of finite type over a perfect field, this transports the
criterion for formal smoothness of a local algebra to the smooth locus.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.Smooth

variable {k : Type u} [Field k] {X : Scheme.{u}}

private noncomputable def stalkFieldIso (x : PrimeSpectrum k) :
    CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk x := by
  let e : k ≃ₐ[k] (Spec.structureSheaf k).presheaf.stalk x :=
    IsLocalization.atUnits k x.asIdeal.primeCompl fun a ha ↦
      (IsUnit.mem_submonoid_iff _).mpr <| isUnit_iff_ne_zero.mpr fun h ↦
      ha (h ▸ x.asIdeal.zero_mem)
  exact e.toRingEquiv.toCommRingCatIso

/-- Via the identification of a field with its unique local ring, the stalk is
essentially of finite type and formal smoothness can be tested over the field. -/
lemma exists_stalk_algebra_formallySmooth_iff (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] (x : X) :
    ∃ _ : Algebra k (X.presheaf.stalk x), Algebra.EssFiniteType k (X.presheaf.stalk x) ∧
      (Algebra.FormallySmooth k (X.presheaf.stalk x) ↔ (π.stalkMap x).hom.FormallySmooth) :=
  let e := stalkFieldIso (π x)
  ⟨((π.stalkMap x).hom.comp e.hom.hom).toAlgebra,
    (RingHom.EssFiniteType.respectsIso.cancel_left_isIso e.hom (π.stalkMap x)).mpr
      (LocallyOfFiniteType.stalkMap π x),
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso e.hom (π.stalkMap x)⟩

lemma essFiniteType_stalk (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (x : X) :
    ∃ _ : Algebra k (X.presheaf.stalk x), Algebra.EssFiniteType k (X.presheaf.stalk x) := by
  obtain ⟨a, ha, -⟩ := exists_stalk_algebra_formallySmooth_iff π x
  exact ⟨a, ha⟩

/-- On a scheme locally of finite presentation over a perfect field, the smooth
locus consists exactly of the points with regular local ring. -/
lemma mem_smoothLocus_iff_regular [PerfectField k]
    (π : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation π] (x : X) :
    x ∈ π.smoothLocus ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨alg, hft, h⟩ := exists_stalk_algebra_formallySmooth_iff π x
  exact Scheme.Hom.mem_smoothLocus.trans
    (h.symm.trans (OAI.RingTheory.LocalAlgebra.regular_iff_formallySmooth k _).symm)

/-- Over a perfect field, regularity of all stalks suffices for smoothness. -/
lemma smooth_of_regular [PerfectField k]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (hX : ∀ x, IsRegularLocalRing (X.presheaf.stalk x)) : Smooth π := by
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact Scheme.Hom.smoothLocus_eq_top_iff.mp <| top_unique fun x _ ↦
    (mem_smoothLocus_iff_regular π x).mpr (hX x)

end OAI.AlgebraicGeometry.Smooth
