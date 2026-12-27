module
import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

open BSDSpec.Periods Common Plate CategoryTheory

namespace Perennial

abbrev Ω := AlgebraicClosure ℚ

variable {A : Type} [CommRing A]

/-- Complex points (fiber), given a ring of functions over algebraic numbers. -/
def locus (i : Ω →+* A) (s : Ω →+* ℂ) : Set (A →+* ℂ) :=
  {x | x.comp i = s}

lemma affine_locus (i : Ω →+* A) (hi : i.Smooth) (s : Ω →+* ℂ) :
    BSDSpec.Periods.Affine (locus i s) :=
  ⟨i, s, hi, rfl⟩

private lemma change_embedding (r s : Ω →+* ℂ) :
    ∃ e : Ω →+* Ω, Function.Bijective e ∧ r.comp e = s := by
  let := r.toAlgebra
  let σ := s.toRatAlgHom
  let e := σ.restrictNormal' Ω
  exact ⟨e.toAlgHom.toRingHom, e.bijective, RingHom.ext fun x => σ.restrictNormal_commutes Ω x⟩

lemma change_locus (i : Ω →+* A) (hi : i.Smooth) (r s : Ω →+* ℂ) :
    ∃ e : Ω →+* Ω, Function.Bijective e ∧
      (i.comp e).Smooth ∧ locus i r = locus (i.comp e) s := by
  obtain ⟨e, he, rfl⟩ := change_embedding r s
  refine ⟨e, he, RingHom.Smooth.comp (.of_bijective he) hi, ?_⟩
  apply Set.ext
  intro x
  change (x.comp i = r) ↔ x.comp (i.comp e) = r.comp e
  rw [← RingHom.comp_assoc]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := he.surjective x
  exact DFunLike.congr_fun h y

lemma affine_exists_locus (s : Ω →+* ℂ) {X : Set (A →+* ℂ)} (h : BSDSpec.Periods.Affine X) :
    ∃ i : Ω →+* A, i.Smooth ∧ X = locus i s := by
  obtain ⟨i, r, hi, rfl⟩ := h
  obtain ⟨_, -, h, e⟩ := change_locus i hi r s
  exact ⟨_, h, e⟩

open AlgebraicGeometry in
lemma exists_spec_iso (X : QP Ω) (ha : IsAffine X.space.scheme.left) :
    ∃ (A : Type) (_ : CommRing A) (i : Ω →+* A) (hi : i.Smooth), Nonempty (X ≅ QP.spec i hi) := by
  have h : X.space.Aff := ⟨ha⟩
  have hs : (algebraMap Ω X.space.Func).Smooth :=
    HasRingHomProperty.Spec_iff.mp ((X.space.prop_func (@Smooth)).mp X.smooth)
  exact ⟨_, _, _, hs, ⟨QP.isoMk X.space.affIso⟩⟩

end Perennial

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
