module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Stopping and bootstrap on an interval

For continuous real-valued functions. The starting point can be either endpoint
(hence the use of `uIcc`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {a b c : ℝ} {f g : ℝ → ℝ}

/-- A bound `f ≤ g` persists up to some point of equality or up to the end. -/
theorem stop_uIcc (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (ha : f a ≤ g a) :
    ∃ t ∈ uIcc a b, (∀ x ∈ uIcc a t, f x ≤ g x) ∧ (f t < g t → t = b) := by
  by_cases done : ∀ x ∈ uIcc a b, f x ≤ g x
  · exact ⟨b, right_mem_uIcc, done, fun _ => rfl⟩
  push Not at done
  have hc : IsCompact {x ∈ uIcc a b | g x ≤ f x} :=
    isCompact_uIcc.of_isClosed_subset (isCompact_uIcc.isClosed.isClosed_le hg hf) inter_subset_left
  obtain ⟨z, hz, hz'⟩ := done
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := hc.exists_isMinOn ⟨z, hz, hz'.le⟩
    (f := fun x => |x - a|) (by fun_prop)
  refine ⟨t, ht, ?_, fun h => (h.not_ge ht').elim⟩
  intro x hx
  by_contra! bad
  have sub := uIcc_subset_uIcc_left (uIcc_subset_uIcc_left ht hx)
  obtain ⟨y, hy, e⟩ := isPreconnected_uIcc.intermediate_value₂ left_mem_uIcc right_mem_uIcc
    (hf.mono sub) (hg.mono sub) ha bad.le
  have near := (abs_sub_left_of_mem_uIcc hy).antisymm
    ((abs_sub_left_of_mem_uIcc hx).trans (hmin ⟨sub hy, e.ge⟩))
  obtain rfl : y = x := by
    rcases mem_uIcc.mp hy with h | h
    · rwa [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2)),
        sub_left_inj] at near
    · rwa [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2)),
        neg_inj, sub_left_inj] at near
  exact bad.ne' e

/-- A bound holds strictly if it holds initially and can be improved. -/
theorem bootstrap_uIcc (hf : ContinuousOn f (uIcc a b)) (ha : f a ≤ c)
    (step : ∀ t ∈ uIcc a b, (∀ x ∈ uIcc a t, f x ≤ c) → f t < c) :
    ∀ t ∈ uIcc a b, f t < c := by
  obtain ⟨t, ht, good, h⟩ := stop_uIcc hf continuousOn_const ha
  obtain rfl := h (step t ht good)
  exact fun x hx => step _ hx fun y hy => good _ (uIcc_subset_uIcc_left hx hy)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
