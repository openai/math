module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Geometry of the slab boxes

Basic scale estimates and boxes API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales

set_option autoImplicit false
public section

open scoped Dominance Price
open Gauge
variable (s : Scales)

lemma pos_r : Ev (0 < s.r) := s.sizes.mono fun h => h.1

lemma r_lt_one : Ev (s.r < 1) := by dominance only [s.r_small]

lemma tiny : Ev (0 < s.w) ∧ Ev (s.w ≤ s.r) ∧ Ev (s.r < 1) ∧ Ev (0 < s.β) ∧
    Ev (s.β ≤ s.w^2) := by
  simp only [← Ev.and_iff]
  evt [s.sizes, s.r_lt_one] with h hr
  unfold w
  price +logs only [h.1, h.2.1, h.2.2.1, hr]

lemma huge : Ev (1 < s.R) ∧ Ev (s.R^8 ≤ s.S) ∧ Ev (s.R^100 ≤ |s.M|) := by
  simp only [← Ev.and_iff]
  evt [s.sizes] with h; exact h.2.2.2

lemma w_small : ¬ ordinary.Dom (1 : ℋ ℝ) s.w := by dominance only [s.r_small, s.tiny]
lemma β_small : ¬ ordinary.Dom (1 : ℋ ℝ) s.β := by dominance only [s.w_small, s.tiny]
lemma w_mag : s.K.Mag 0 s.w := by
  unfold w
  dominance only [s.r_mag]
lemma β_mag : s.K.Mag 0 s.β := by
  have h : Ev (s.r^500 ≤ s.β) := s.sizes.mono fun h => h.2.1
  dominance only [s.r_mag, s.w_mag, h, s.tiny]

/-- Typical flow displacement negligible compared to the box radius. -/
lemma room (C : ℝ) (hc : 0 < C) : ¬ ordinary.Dom (C * s.w) s.β := by
  dominance only [s.tiny, s.w_small, hc]

lemma fits_room {C : ℝ} (hc : 0 < C) {E : Type} [NormedAddCommGroup E]
    {v : ℋ E} (h : ordinary.Dom v s.β) :
    Ev (‖v‖ < C * s.w) := by
  dominance only [s.tiny, h, s.room C hc, hc]

section
variable [Cur]

lemma med_subset_big : s.med ⊆ s.big :=
  fun _ h => ⟨h.1.trans (by norm_num), h.2.trans_le
    (mul_le_mul_of_nonneg_right (by norm_num) (by unfold w; positivity))⟩

lemma box_subset_med : s.box ⊆ s.med :=
  fun _ h => ⟨h.1.trans (by norm_num), h.2.trans_le
    (le_mul_of_one_le_left (by unfold w; positivity) (by norm_num))⟩

lemma box_subset_big : s.box ⊆ s.big := s.box_subset_med.trans s.med_subset_big

omit [Cur] in
lemma open_rect (a b : ℝ) : IsOpen {y : X 4 | |y 0| < a ∧ ‖X.tail y‖ < b} :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt (continuous_pi fun i => continuous_apply i.succ).norm continuous_const)

lemma open_big : IsOpen s.big := open_rect ..
lemma open_med : IsOpen s.med := open_rect ..
lemma open_box : IsOpen s.box := open_rect ..

end

lemma cap_up {m n : ℕ} (h : m ≤ n) (i : Fin 4) :
    s.K.g.Dom (s.cap m i) (s.cap n i) := by
  cases i using Fin.cases with
  | zero => exact Dom.refl
  | succ i =>
    change s.K.g.Dom (s.R ^ m) (s.R ^ n)
    apply Dom.of_le
    evt [s.huge.1] with hr
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_right₀ (hr.le.trans (le_abs_self _)) h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales
