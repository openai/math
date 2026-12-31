module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Comparison

/-!
# Estimates on sequences with positive steps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.PositiveSteps

set_option autoImplicit false

public section

open Filter
variable {B : ℕ → ℝ}

lemma slope (h : PositiveSteps B) :
    ∃ c > (0 : ℝ), ∃ C, ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      c * (m - (n:ℝ)) ≤ B m - B n ∧ B m - B n ≤ C * (m - (n:ℝ)) := by
  obtain ⟨c, hc, C, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨c, hc, C, eventually_atTop.2 ⟨N, fun n hn m hm => ?_⟩⟩
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have e := hN m (hn.trans hm)
    rw [Nat.cast_succ, add_comm _ 1, add_sub_assoc, mul_add, mul_one, mul_add C, mul_one,
      ← sub_add_sub_cancel (B _) (B m) (B n)]
    exact ⟨add_le_add e.1 ih.1, add_le_add e.2 ih.2⟩

lemma bounds (h : PositiveSteps B) :
    ∃ c > (0 : ℝ), ∃ C, ∀ᶠ n : ℕ in atTop, c * n ≤ B n ∧ B n ≤ C * n := by
  obtain ⟨c, hc, C, H⟩ := h.slope
  obtain ⟨k, hk⟩ := H.exists
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have h₁ := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hdc)
  refine ⟨d, hd, C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop k,
    h₁.eventually (eventually_ge_atTop (c * k - B k)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B k - C * k))]
    with n hn h₂ h₃
  constructor
  · linear_combination (hk n hn).1 + h₂
  · linear_combination (hk n hn).2 + h₃

lemma tendsto (h : PositiveSteps B) : Tendsto B atTop atTop := by
  obtain ⟨c, hc, _, H⟩ := h.bounds
  exact tendsto_atTop_mono' _ (H.mono fun _ h => h.1) (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.PositiveSteps
