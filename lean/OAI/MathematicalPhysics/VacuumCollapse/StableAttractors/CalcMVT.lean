module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

-- internal

/-!
# Mean value helpers

Variants of `domain_mvt` on segments, with vector target (one test
point suffices to control the entire norm), and on unordered intervals.
Using the closed interval in the conclusion lets all the statements
apply to degenerate segments as well.

In particular the vector inequalities don't require computing a
uniform bound on derivatives to invoke them. They can be used to push
a bad example with a large endpoint difference to one with a large
derivative. This format also plays well with nonstandard analysis:
transfer, then apply estimates at a hyperreal test point.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

theorem mvt_segment_offset {f : E → F} {g : E → E →L[ℝ] F} {x y : E} (b : F)
    (h : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f (g z) (segment ℝ x y) z) :
    ∃ z ∈ segment ℝ x y, ‖f y - f x - b‖ ≤ ‖g z (y-x) - b‖ := /-impl-/ by
  obtain ⟨L, small, e⟩ := exists_dual_vector'' ℝ (f y - f x - b)
  obtain ⟨z, hz, eq⟩ := domain_mvt
    (fun z hz => L.hasFDerivAt.comp_hasFDerivWithinAt z (h z hz))
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
  refine ⟨z, hz, ?_⟩
  change L (f y) - L (f x) = L (g z (y-x)) at eq
  change L (f y - f x - b) = ‖f y - f x - b‖ at e
  rw [← e, map_sub, map_sub, eq, ← map_sub]
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) small))

theorem mvt_segment_norm {f : E → F} {g : E → E →L[ℝ] F} {x y : E}
    (h : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f (g z) (segment ℝ x y) z) :
    ∃ z ∈ segment ℝ x y, ‖f y - f x‖ ≤ ‖g z (y-x)‖ := /-impl-/ by
  simpa only [sub_zero] using mvt_segment_offset 0 h

theorem mvt_uIcc_norm {f g : ℝ → F}
    (h : ∀ t ∈ uIcc a b, HasDerivWithinAt f (g t) (uIcc a b) t) :
    ∃ t ∈ uIcc a b, ‖f b - f a‖ ≤ |b-a| * ‖g t‖ := /-impl-/ by
  rw [← segment_eq_uIcc] at h ⊢
  obtain ⟨t, ht, le⟩ := mvt_segment_norm (fun t ht => (h t ht).hasFDerivWithinAt)
  change ‖f b - f a‖ ≤ ‖(b-a) • g t‖ at le
  rw [norm_smul] at le
  exact ⟨t, ht, le⟩

variable {f g f' g' : ℝ → ℝ}

theorem mvt_uIcc_within
    (h : ∀ t ∈ uIcc a b, HasDerivWithinAt f (f' t) (uIcc a b) t) :
    ∃ t ∈ uIcc a b, f b - f a = f' t * (b-a) := /-impl-/ by
  obtain ⟨t, ht, e⟩ := domain_mvt (fun t ht => (h t ht).hasFDerivWithinAt)
    (convex_Icc ..) left_mem_uIcc right_mem_uIcc
  rw [segment_eq_uIcc] at ht
  exact ⟨t, ht, e.trans (mul_comm ..)⟩

theorem mvt_uIcc (h : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) :
    ∃ t ∈ uIcc a b, f b - f a = f' t * (b-a) := /-impl-/
  mvt_uIcc_within fun t ht => (h t ht).hasDerivWithinAt

theorem mvt_Icc_within (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) :
    ∃ t ∈ Icc a b, f b - f a = f' t * (b-a) := /-impl-/ by
  rw [← uIcc_of_le hab] at h ⊢
  exact mvt_uIcc_within h

theorem cauchy_mvt_uIcc (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t) :
    ∃ t ∈ uIcc a b, (f b - f a) * g' t = (g b - g a) * f' t := /-impl-/ by
  obtain ⟨t, ht, e⟩ := mvt_uIcc fun t ht =>
    ((hg t ht).const_mul (f b - f a)).sub ((hf t ht).const_mul (g b - g a))
  refine ⟨t, ht, ?_⟩
  by_cases ne : b = a
  · simp [ne]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ne)
  rw [← e]
  dsimp
  ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
