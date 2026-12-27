module
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-! Smooth coordinates for schemes: auxiliary geometry for the Land wrappers. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSD.Moon.ChartScheme

variable {X Y : Scheme.{0}}

/-- On relative affine space. As in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace` for
a relative space over a ring, use that the polynomial algebra is standard smooth. -/
public lemma relativeDimension (I : Type) [Finite I] (X : Scheme.{0}) :
    SmoothOfRelativeDimension (Nat.card I) (𝔸(I; X) ↘ X) := by
  let b := X.toSpecΓ
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := Nat.card I)
  refine MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension _)
    (AffineSpace.isPullback_map (n := I) b) ?_
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _)
    (AffineSpace.SpecIso I _).inv, AffineSpace.SpecIso_inv_over]
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    Common.Sch.AffineSpace.standard_C

private lemma standard (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (i : U ≤ f ⁻¹ᵁ V) {n : ℕ}
    (h : (f.appLE V U i).hom.IsStandardSmoothOfRelativeDimension n) :
    ∃ e : U.toScheme ⟶ 𝔸(Fin n; Y), Etale e ∧
      e ≫ (𝔸(Fin n; Y) ↘ Y) = U.ι ≫ f := by
  obtain ⟨k, hk, he⟩ := h.exists_etale_mvPolynomial
  refine ⟨hu.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom k) ≫ (AffineSpace.SpecIso (Fin n) _).inv ≫
    AffineSpace.map _ hv.fromSpec, ?_, ?_⟩
  · have : Etale (Spec.map (CommRingCat.ofHom k)) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 he
    have : Etale (AffineSpace.map (Fin n) hv.fromSpec) :=
      MorphismProperty.of_isPullback (P := @Etale) (AffineSpace.isPullback_map hv.fromSpec).flip inferInstance
    infer_instance
  · rw [Category.assoc, Category.assoc, Category.assoc, AffineSpace.map_over,
      AffineSpace.SpecIso_inv_over_assoc, ← Spec.map_comp_assoc]
    have eq : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom k = f.appLE V U i :=
      CommRingCat.hom_ext hk
    rw [eq, IsAffineOpen.SpecMap_appLE_fromSpec f hv hu,
      IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]

public lemma smooth (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (U : X.Opens) (n : ℕ) (e : U.toScheme ⟶ 𝔸(Fin n; Y)),
      IsAffineOpen U ∧ x ∈ U ∧ Etale e ∧ e ≫ (𝔸(Fin n; Y) ↘ Y) = U.ι ≫ f := by
  obtain ⟨V,hv,U,hu,hx,i,h⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n,h⟩ := Common.Sch.exists_n_standard h
  obtain ⟨e,he⟩ := standard f hu hv i h
  exact ⟨U,n,e,hu,hx,he⟩

public lemma smooth_dim {n : ℕ} (f : X ⟶ Y)
    (h : SmoothOfRelativeDimension n f) (x : X) :
    ∃ (U : X.Opens) (e : U.toScheme ⟶ 𝔸(Fin n; Y)),
      IsAffineOpen U ∧ x ∈ U ∧ Etale e ∧ e ≫ (𝔸(Fin n; Y) ↘ Y) = U.ι ≫ f := by
  obtain ⟨V,hv,U,hu,hx,i,h'⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  obtain ⟨e,he⟩ := standard f hu hv i h'
  exact ⟨U,e,hu,hx,he⟩

end BSD.Moon.ChartScheme

end OAI.NumberTheory.BirchSwinnertonDyer
