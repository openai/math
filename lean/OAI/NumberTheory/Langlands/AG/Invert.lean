module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.Away
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Affineness via localization -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

/-- Given a mono to an affine representing invertibility of a set of elements,
identify it with localization. -/
lemma iso_of_range_units (f : X ⟶ Y) [Mono f] (e : Spec A ≅ Y) (S : Submonoid A)
    (h : ∀ {B} (φ : A ⟶ B), e.hom.app φ ∈ Set.range f.app ↔ ∀ s : S, IsUnit (φ (s : A))) :
    ∃ i : Spec (LocAlg S) ≅ X, i.hom ≫ f = Spec.map (toLoc S) ≫ e.hom := by
  obtain ⟨x, hx⟩ := (h _).mpr (isUnit_toLoc S)
  have square {B} (φ : LocAlg S ⟶ B) :
      f.app (X.map φ x) = e.hom.app (toLoc S ≫ φ) := by
    erw [f.naturality, hx, ← e.hom.naturality]
    rfl

  have hi : IsIso (ofPoint x) := by
    rw [Space.isIso_iff_bijective]
    intro B
    constructor
    · intro φ ψ h'
      apply (cancel_epi (toLoc S)).mp
      apply Space.app_injective e.hom
      erw [← square, ← square]
      exact congrArg f.app h'
    · intro y
      obtain ⟨φ, hφ⟩ := ((Space.isIso_iff_bijective e.hom).mp inferInstance B).2 (f.app y)
      obtain ⟨ψ, rfl⟩ := exists_liftLoc S φ ((h φ).mp ⟨y, hφ.symm⟩)
      exact ⟨ψ, Space.app_injective f ((square ψ).trans hφ)⟩
  exact ⟨asIso (ofPoint x), Space.hom_ext fun _ φ => square φ⟩

variable {ι : Type*} (f : X ⟶ Y) [Mono f]
    (d : ∀ {A}, Y A → ι → A)
    (nat : ∀ {A B} (φ : A ⟶ B) y i, d (Y.map φ y) i = φ (d y i))
    (h : ∀ {A} (y : Y A), y ∈ Set.range f.app ↔ ∀ i, IsUnit (d y i))

include nat h

lemma IsAffine.of_range_units (hy : IsAffine Y) : IsAffine X := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  let y := e.hom.app (𝟙 A)
  let S := Submonoid.closure (Set.range (d y))
  obtain ⟨i,_⟩ := iso_of_range_units f e S fun φ => by
    rw [h, show e.hom.app φ = Y.map φ y from e.hom.naturality φ (𝟙 A)]
    simp only [nat]
    refine ⟨?_, fun H i => H ⟨_, Submonoid.subset_closure ⟨i, rfl⟩⟩⟩
    rintro H ⟨s,hs⟩
    change IsUnit (φ.hom s)
    induction hs using Submonoid.closure_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact H i
    | one => simp
    | mul _ _ _ _ hx hy => rw [map_mul]; exact hx.mul hy
  exact ⟨_, ⟨i⟩⟩

lemma OpenImm.of_range_units_affine [Finite ι] (hy : IsAffine Y) : OpenImm f := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  let := Fintype.ofFinite ι
  let y := e.hom.app (𝟙 A)
  let a := ∏ i, d y i
  obtain ⟨i,hi⟩ := iso_of_range_units f e (Submonoid.powers a) fun φ => by
    rw [h, show e.hom.app φ = Y.map φ y from e.hom.naturality φ (𝟙 A)]
    simp only [nat]
    have e : IsUnit (φ.hom a) ↔ ∀ i, IsUnit (φ (d y i)) := by
      simp [a, IsUnit.prod_iff]
    rw [← e]
    refine ⟨?_, fun H => H ⟨a, 1, pow_one _⟩⟩
    rintro H ⟨_, n,rfl⟩
    change IsUnit (φ.hom (a^n))
    rw [map_pow]
    exact H.pow ..
  rw [← i.inv_hom_id_assoc f, hi]
  exact (OpenImm.of_isIso _).comp ((openImm_toAway a).comp (.of_isIso _))

end OAI.NumberTheory.Langlands.AG
