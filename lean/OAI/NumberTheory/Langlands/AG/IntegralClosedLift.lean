module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Lifting points over closed valuation rings -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k} [IsDomain A]

open scoped Ideal.Quotient

private lemma retract (v : VClosed A) (φ : A ⟶ B) (h : φ.hom.toRingHom.IsIntegral)
    (q : PrimeSpectrum B) (e : primeMap φ q = ⊥) :
    ∃ ψ, Spec.map ψ ≫ Spec.map φ = 𝟙 _ := by
  have := v.valuation
  have := v.algClosed
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp h
  have : Module.IsTorsionFree A (B ⧸ q.asIdeal) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro x hx
    rw [IsScalarTower.algebraMap_apply _ B] at hx
    have : x ∈ (primeMap φ q).asIdeal :=
      show algebraMap (↑A) (↑B) x ∈ q.asIdeal from Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [e] at this
    exact this
  let g := (IsAlgClosed.lift : B ⧸ q.asIdeal →ₐ[A] FractionRing A).comp
    (Ideal.Quotient.mkₐ A q.asIdeal)
  let : Algebra B (FractionRing A) := g.toRingHom.toAlgebra
  have : IsScalarTower A B (FractionRing A) := .of_algebraMap_eq fun x => (g.commutes x).symm
  let r : B →ₐ[A] A := IsIntegralClosure.lift A A (FractionRing A)
  refine ⟨CommAlgCat.ofHom (r.restrictScalars k),?_⟩
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact r.commutes x

lemma IntegralMap.vClosed_lift {f : X ⟶ Y} (h : IntegralMap f)
    (v : VClosed A) (y : Y A) (hy : point y ⊥ ∈ Set.range (ptMap f)) :
    ∃ x, f.app x = y := by
  have s := pb.isPullback f (ofPoint y)
  obtain ⟨B,⟨e⟩⟩ := h.affine s
  let φ := (e.hom ≫ pb.snd ..).app (𝟙 B)
  have t : IsPullback (e.hom ≫ pb.fst ..) (Spec.map φ) f (ofPoint y) := by
    rw [show Spec.map φ = _ from ofPoint_app_id (e.hom ≫ pb.snd ..)]
    exact s.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  obtain ⟨x,hx⟩ := hy
  obtain ⟨p,-,hp⟩ := t.exists_pt x ((ptSpec A).symm ⊥)
    (by rw [ptMap_ofPoint,hx,Homeomorph.apply_symm_apply])
  obtain ⟨ψ,hψ⟩ := retract v φ (h.ring t) (ptSpec B p)
    (by erw [← ptSpec_ptMap,hp,Homeomorph.apply_symm_apply])
  refine ⟨(Spec.map ψ ≫ (e.hom ≫ pb.fst ..)).app (𝟙 A), ?_⟩
  erw [← comp_app,Category.assoc,t.w,← Category.assoc,hψ,Category.id_comp]
  simp

end OAI.NumberTheory.Langlands.AG

