module

public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Strict fully faithful maps and diagrams
-/

public section

namespace OAI.NumberTheory.Langlands.DG.Strict

open CategoryTheory Diag

-- The diagram projections here involve deeply nested dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

variable {C : DGCat} {D : DGCat} (F : Strict C D) {K : Shape}
    (X Y : Diag K C)

lemma post_map_bijective
    (h : ∀ i j, Function.Bijective (@F.map (X.ob i) (Y.ob j))) :
    Function.Bijective (@(F.post K).map X Y) := by
  constructor
  · intro x y e
    refine hom_ext fun a => (h _ _).injective ?_
    rw [← eval_post, ← eval_post, e]
  intro x
  induction x using Gr.induction with
  | add a b hi hj =>
    obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    exact ⟨x+y, map_add _ _ _⟩
  | pure m x d =>
    let e i j := LinearEquiv.ofBijective F.map.val (h i j)
    let a i j : K.edge i j →ₗ[ℚ] C.hom (X.ob i) (Y.ob j) :=
      (e i j).symm.toLinearMap.comp (eval x)
    have eq i j t : F.map (a i j t) = eval x t :=
      (e i j).apply_symm_apply _
    have ha i j : OfDeg m (a i j) := by
      intro n t ht
      refine F.map.deg_of (h i j).injective ?_
      rw [eq]
      exact deg_eval d ht
    refine ⟨co.symm (Shape.mkCo (a _ _) m ha), ?_⟩
    refine hom_ext fun t => ?_
    rw [eval_post]
    exact eq _ _ _

lemma post_h_bijective
    (h : ∀ i j, Function.Bijective (@F.map (X.ob i) (Y.ob j))) :
    Function.Bijective (fun f : X ⟶ Y => (F.post K).h.map f) := by
  simp_rw [← arr_eq]
  exact Chain.quasiIso_of_bijective _ (F.post_map_bijective X Y h) 0

lemma post_qff_of_bijective (K : Shape)
    (h : ∀ x y, Function.Bijective (@F.map x y)) :
    (F.post K).QFF :=
  fun x y => Chain.quasiIso_of_bijective _ (F.post_map_bijective x y (fun _ _ => h ..))

end OAI.NumberTheory.Langlands.DG.Strict
