module

public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeBase
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.ImageDegree

/-!
# Affine linear images
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

variable {I J : Type} [Finite I] [Finite J] {s : Set (I → ℂ)}

omit [Finite J] in
private lemma append (s : Set (I → ℂ)) (y : J → coords s)
    (hy : ∀ j, y j ∈ productsLe ℂ (tuple s) 1) :
    IsHilbertPoly ℂ (Sum.elim (tuple s) y) (HP s) := by
  have e : Submodule.span ℂ (insert 1 (range (Sum.elim (tuple s) y))) =
      Submodule.span ℂ (insert 1 (range (tuple s))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (insert_subset_insert (range_subset_iff.mpr (fun i => ⟨.inl i,rfl⟩))))
    rintro _ (rfl | ⟨i|j,rfl⟩)
    · exact Submodule.subset_span (.inl rfl)
    · exact Submodule.subset_span (.inr ⟨i,rfl⟩)
    · specialize hy j; rw [productsLe,pow_one] at hy; exact hy
  unfold IsHilbertPoly hilbert productsLe
  rw [e]
  exact hp s

lemma linear_image (hs : ZI s) (f : (I → ℂ) → J → ℂ) (p : J → MvPolynomial I ℂ)
    (hd : ∀ j, (p j).totalDegree ≤ 1) (he : ∀ x j, eval x (p j) = f x j) :
    deg (f '' s) ≤ deg s := by
  have := domain hs
  have hf : Regular f := regular_pi_iff.mpr fun j =>
    (regular_id.mv_eval (p j)).congr (fun x => he x j)
  let g : s → f '' s := fun x => ⟨f x,mem_image_of_mem _ x.property⟩
  have hg : Regular g := (hf.comp regular_subtype_val).subtype_mk _
  have hi := hg.injective_pull_iff.mpr (by
    rw [(show Function.Surjective g by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩).range_eq, zClosure_univ])
  let y := hg.pull ∘ tuple (f '' s)
  have hy (j) : y j ∈ productsLe ℂ (tuple s) 1 := by
    have e : aeval (tuple s) (p j) = y j := by
      ext x
      rw [tuple_eval, aeval_eq_eval, he]
      rfl
    exact e ▸ aeval_productsLe (hd j) _
  rw [← Nat.cast_le (α := ℚ), deg_cast, deg_cast]
  exact ImageDegree.monotone (hp_transport _ hi) (append _ y hy)
    (range_subset_iff.mpr fun j => ⟨.inr j,rfl⟩)

lemma projection (hs : ZI s) (f : J → I) :
    deg ((fun x => x ∘ f) '' s) ≤ deg s :=
  linear_image hs _ (fun j => X (f j)) (fun _ => (totalDegree_X _).le) (fun _ _ => eval_X _)

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
