module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Ordinary uniform constants for domination

`Dom.uniform` gives uniform bounds on internal sets. In the
ordinary gauge, enlarge its factor to a standard positive real.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom

set_option autoImplicit false

variable {I E : ℋ (Type*)} [∀ [Cur], Norm E] [∀ [Cur], Nonempty I]
  {p : ℋ (I → Prop)} {x : ℋ (I → E)}

theorem uniform_ordinary {a : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, Ev (p i) → ordinary.Dom (x i) (a i)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ i, p i → ‖x i‖ ≤ C * |a i|) := by
  obtain ⟨c, ⟨C, hc⟩, hu⟩ := uniform h
  refine ⟨Max.max C 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  evt [hc, hu]
  rw [abs_one, mul_one] at hc
  have hc := (le_abs_self _).trans (hc.trans (le_max_left C 1))
  exact fun i hi => (hu.2 i hi).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

theorem uniform_ordinary_one (h : ∀ i : ℋ I, Ev (p i) → ordinary.Dom (x i) 1) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ i, p i → ‖x i‖ ≤ C) := by
  simpa only [abs_one, mul_one] using uniform_ordinary (a := fun _ => 1) h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom
