module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Comparing weights
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

variable {s t : ℋ ℝ}

/-- Paying a fixed offset doesn't hurt exponential bounds. -/
lemma exp_dom_offset {C : ℝ} (h : Ev (s ≤ t + C)) {G : Gauge} :
    G.Dom (Real.exp s) (Real.exp t) := by
  apply Gauge.Dom.of_const (C := Real.exp C)
  evt [h]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, add_comm, Real.exp_le_exp]
  exact h

namespace Ep.Weight

variable {γ : ℋ ℝ}

lemma bd (wt : Weight γ) : K.Bd 0 γ := by
  obtain ⟨a, b⟩ := wt.bounded
  apply (K.const_bd a).mono_left
  evt [wt.nonneg, b] with n b
  rw [Real.norm_of_nonneg n, Real.norm_of_nonneg (n.trans b)]
  exact b

/-- Exponential time weight comparison, allowing bounded offsets. -/
lemma exp_le (wt : Weight γ) {r : ℝ} (h : Ev (s ≤ t + r)) :
    K.g.Dom (Real.exp (γ * s)) (Real.exp (γ * t)) := by
  obtain ⟨a, b⟩ := wt.bounded
  apply exp_dom_offset (C := a * |r|)
  evt [wt.nonneg, h, b] with n h b
  apply (mul_le_mul_of_nonneg_left h n).trans
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self _) n).trans
    (mul_le_mul_of_nonneg_right b (abs_nonneg _)))

lemma exp_mono (wt : Weight γ) (h : Ev (s ≤ t)) :
    K.g.Dom (Real.exp (γ * s)) (Real.exp (γ * t)) :=
  wt.exp_le (r := 0) (by simpa only [add_zero] using h)

end Ep.Weight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
