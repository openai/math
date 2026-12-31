module

public import OAI.NumberTheory.Langlands.AG.SpaceResidue
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Equality of points

Two points coincide iff they coincide over a common field.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open scoped TensorProduct in
private lemma amalgamate_field (φ : A ⟶ B) (ψ : A ⟶ C)
    (hA : IsField A) [Nontrivial B] [Nontrivial C] :
    ∃ (D : _) (α : B ⟶ D) (β : C ⟶ D), φ ≫ α = ψ ≫ β ∧ Nontrivial D := by
  let := hA.toField
  let := φ.hom.toRingHom.toAlgebra
  let := ψ.hom.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.hom.commutes r).symm
  let : IsScalarTower k A C := .of_algebraMap_eq fun r => (ψ.hom.commutes r).symm
  let D := B ⊗[A] C
  let i : B →ₐ[A] D := Algebra.TensorProduct.includeLeft
  let j : C →ₐ[A] D := Algebra.TensorProduct.includeRight
  refine ⟨CommAlgCat.of k D, CommAlgCat.ofHom (i.restrictScalars k),
    CommAlgCat.ofHom (j.restrictScalars k), ?_, ?_⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => (i.commutes a).trans (j.commutes a).symm)
  · exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      A B C (algebraMap A C).injective


lemma amalgamate_prime (φ : A ⟶ B) (ψ : A ⟶ C)
    (p : PrimeSpectrum B) (q : PrimeSpectrum C)
    (h : primeMap φ p = primeMap ψ q) :
    ∃ (D : _) (α : B ⟶ D) (β : C ⟶ D) (r : _),
      φ ≫ α = ψ ≫ β ∧ primeMap α r = p ∧ primeMap β r = q := by
  obtain ⟨a,ha⟩ := exists_liftResidue (primeMap φ p) (φ ≫ toResidue p)
    (Field.toIsField _) ⊥ (by simp)
  obtain ⟨b,hb⟩ := exists_liftResidue (primeMap φ p) (ψ ≫ toResidue q)
    (Field.toIsField _) ⊥ (by simpa using h.symm)
  obtain ⟨D,α,β,e,hD⟩ := amalgamate_field a b (Field.toIsField _)
  refine ⟨D, toResidue p ≫ α, toResidue q ≫ β,
    Classical.ofNonempty, ?_, by simp, by simp⟩
  rw [← Category.assoc, ← ha, Category.assoc, e, ← Category.assoc, hb, Category.assoc]

namespace Space

variable {X : Space k}

/-- Two representatives give the same point iff they coincide in some
common ring with prime lying over both given primes. -/
lemma point_eq_iff (x : X A) (p : PrimeSpectrum A) (y : X B) (q : PrimeSpectrum B) :
    point x p = point y q ↔
      ∃ (D : _) (φ : A ⟶ D) (ψ : B ⟶ D) (r : _),
        primeMap φ r = p ∧ primeMap ψ r = q ∧ X.map φ x = X.map ψ y := by

  refine ⟨fun h => ?_, ?_⟩
  · let R {B} (y : X B) (q : PrimeSpectrum B) :=
      ∃ (D : _) (φ : A ⟶ D) (ψ : B ⟶ D) (r : _),
        primeMap φ r = p ∧ primeMap ψ r = q ∧ X.map φ x = X.map ψ y
    let S := Pt.lift R (by
      intro B C χ y q
      apply propext
      constructor
      · rintro ⟨D,φ,ψ,r,hp,hq,e⟩
        exact ⟨D,φ,χ ≫ ψ,r,hp,by rw [primeMap_comp,hq],by rwa [map_comp]⟩
      · rintro ⟨D,φ,ψ,r,hp,hq,e⟩
        obtain ⟨E,α,β,t,comm,hr,hq'⟩ := amalgamate_prime ψ χ r q hq
        refine ⟨E,φ ≫ α,β,t,by rw [primeMap_comp,hr,hp],hq',?_⟩
        rw [map_comp, e, ← map_comp, comm, map_comp])
    change S (point y q)
    rw [← h]
    exact ⟨A,𝟙 A,𝟙 A,p,rfl,rfl,rfl⟩
  · rintro ⟨D,φ,ψ,r,rfl,rfl,e⟩
    rw [← point_map, ← point_map, e]


/-- Two representatives give the same point iff they coincide over a
common field. -/
lemma point_eq_iff_field (x : X A) (p : PrimeSpectrum A)
    (y : X B) (q : PrimeSpectrum B) :
    point x p = point y q ↔
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
        (φ : A ⟶ CommAlgCat.of k K) (ψ : B ⟶ CommAlgCat.of k K),
        primeMap φ ⊥ = p ∧ primeMap ψ ⊥ = q ∧ X.map φ x = X.map ψ y := by
  rw [point_eq_iff]
  constructor
  · rintro ⟨D,φ,ψ,r,hp,hq,e⟩
    exact ⟨residueAlg r, inferInstance, inferInstance, φ ≫ toResidue r,
      ψ ≫ toResidue r, by simpa, by simpa, by rw [map_comp,map_comp,e]⟩
  · rintro ⟨K,hK,hA,φ,ψ,h⟩
    exact ⟨_,φ,ψ,⊥,h⟩

lemma injective_ptMap {Y : Space k} (f : X ⟶ Y) [h : Mono f] :
    Function.Injective (ptMap f) := by
  intro x y
  cases x; cases y
  rw [ptMap_point, ptMap_point, point_eq_iff, point_eq_iff]
  rintro ⟨D,φ,ψ,r,hp,hq,e⟩
  exact ⟨D,φ,ψ,r,hp,hq, (mono_iff_injective f).mp h D (by rwa [f.naturality, f.naturality])⟩

end Space
end OAI.NumberTheory.Langlands.AG
