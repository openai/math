module

import Mathlib.Algebra.Module.Projective
public import OAI.NumberTheory.Langlands.DG.DegInd
import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

variable {A B : Ch} (f : Chain A B)
open Function


namespace Chain

theorem project_map (n) (x) : f (A.project n x) = B.project n (f x) := by
  induction x using Gr.induction with
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | pure m x hx =>
    by_cases h : n = m
    · subst m
      rw [Gr.project_eq hx, Gr.project_eq (f.deg hx)]
    · rw [Gr.project_zero hx h,Gr.project_zero (f.deg hx) h,map_zero]

private theorem purify (g : B →ₗ[ℚ] A) :
    ∃ g' : B →ₗ[ℚ] A,
      (∀ {n x}, Deg n x → Deg n (g' x)) ∧
      ∀ {n x}, Deg n x → g' x = A.project n (g x) := by
  let g' := Gr.lift (fun n => A.project n ∘ₗ g ∘ₗ (B.piece n).subtype)
  have h {n x} (d : Deg n x) : g' x = A.project n (g x) := Gr.lift_apply _ d
  exact ⟨g', fun d => by rw [h d]; exact Gr.project_deg .., h⟩

theorem split_inj (h : Injective f) :
    ∃ g : B →ₗ[ℚ] A, (∀ {n x}, Deg n x → Deg n (g x)) ∧ ∀ x, g (f x) = x := by
  obtain ⟨u,eu⟩ := f.val.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e x : u (f x) = x := LinearMap.congr_fun eu x
  obtain ⟨g,d,s⟩ := purify u
  refine ⟨g,d,fun x => ?_⟩

  induction x using Gr.induction with
  | add _ _ a b => rw [map_add,map_add,a,b]
  | pure n x hx => rw [s (f.deg hx),e,Gr.project_eq hx]

theorem split_surj (h : Surjective f) :
    ∃ g : B →ₗ[ℚ] A, (∀ {n x}, Deg n x → Deg n (g x)) ∧ ∀ x, f (g x) = x := by
  obtain ⟨u,eu⟩ := f.val.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  have e x : f (u x) = x := LinearMap.congr_fun eu x
  obtain ⟨g,d,s⟩ := purify u
  refine ⟨g,d,fun x => ?_⟩
  induction x using Gr.induction with
  | add _ _ a b => rw [map_add,map_add,a,b]
  | pure n x hx => rw [s hx,project_map,e,Gr.project_eq hx]

end Chain
end OAI.NumberTheory.Langlands.DG
