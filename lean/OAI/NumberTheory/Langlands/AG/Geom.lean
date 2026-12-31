module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-! # Lifting geometric points -/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {Ω : Type} [Field Ω]
  [Algebra k Ω] [IsAlgClosed Ω]

open scoped Ideal.Quotient

private lemma retraction {A : CommAlgCat.{0} k} [Nontrivial A]
    (φ : (CommAlgCat.of k Ω) ⟶ A)
    (h : φ.hom.toRingHom.FiniteType ∨ φ.hom.toRingHom.IsIntegral) :
    ∃ ψ : A ⟶ (CommAlgCat.of k Ω), Spec.map ψ ≫ Spec.map φ = 𝟙 _ := by
  let : Algebra Ω A := φ.hom.toRingHom.toAlgebra
  let : IsScalarTower k Ω A := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  obtain ⟨I, _⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have : Algebra.IsIntegral Ω (A ⧸ I) := by
    rcases h with h | h
    · have : Algebra.FiniteType Ω A := h
      have := finite_of_finite_type_of_isJacobsonRing Ω (A ⧸ I)
      infer_instance
    · have : Algebra.IsIntegral Ω A := algebraMap_isIntegral_iff.mp h
      infer_instance
  let g := (IsAlgClosed.lift : (A ⧸ I) →ₐ[Ω] Ω).comp (Ideal.Quotient.mkₐ Ω I)
  refine ⟨CommAlgCat.ofHom (g.restrictScalars k), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact g.commutes x

variable {f : X ⟶ Y}

lemma Locally.exists_lift_geom (h : LocallyFiniteType f) (p : Spec (.of k Ω) ⟶ Y)
    (t) (ht : ptMap p t ∈ Set.range (ptMap f)) :
    ∃ q, q ≫ f = p := by
  have sq := pb.isPullback f p
  have : IsScheme (pb f p) := h.representable sq
  obtain ⟨x, hx⟩ := ht
  obtain ⟨u, -⟩ := sq.exists_pt x t hx
  obtain ⟨A, c, hc, v, -⟩ := IsScheme.exists_chart u
  let φ := (pb.snd f p).app c
  have : Nontrivial A := v.nontrivial
  obtain ⟨ψ, hψ⟩ := retraction φ (.inl (h.charts sq c hc))
  refine ⟨Spec.map ψ ≫ ofPoint c ≫ pb.fst f p, ?_⟩
  rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc (ofPoint c),
    ofPoint_comp, ← Category.assoc]
  change (Spec.map ψ ≫ Spec.map φ) ≫ p = _
  rw [hψ, Category.id_comp]

lemma AffineWith.exists_lift_geom (h : IntegralMap f) (p : Spec (.of k Ω) ⟶ Y)
    (t) (ht : ptMap p t ∈ Set.range (ptMap f)) :
    ∃ q, q ≫ f = p := by
  have sq := pb.isPullback f p
  obtain ⟨x, hx⟩ := ht
  obtain ⟨u, -⟩ := sq.exists_pt x t hx
  obtain ⟨A, ⟨e⟩⟩ := h.affine sq
  have : Nontrivial A := (ptSpec A (ptMap e.inv u)).nontrivial
  let φ := (e.hom ≫ pb.snd _ _).app (𝟙 A)
  have hφ : Spec.map φ = e.hom ≫ pb.snd _ _ := ofPoint_app_id _
  have sq' : IsPullback (e.hom ≫ pb.fst _ _) (Spec.map φ) f p := by
    rw [hφ]
    exact sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  obtain ⟨ψ, hψ⟩ := retraction φ (.inr (h.ring sq'))
  exact ⟨Spec.map ψ ≫ (e.hom ≫ pb.fst f p),
    by rw [Category.assoc, sq'.w, ← Category.assoc, hψ, Category.id_comp]⟩

end OAI.NumberTheory.Langlands.AG
