module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# From mean redshift to curvature exponent

Elementary comparisons used for the invariant of Theorem B and to
choose the open interval. Corresponds to “Curvature in causal diamonds”, §“From
redshift to separation.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

/-- Exponent in the Kretschmann power law: 4 from curvature scaling,
`2 - κ` from the clock. Time normalized to unit log-scale change. -/
def exponent (κ : ℝ) : ℝ := 4 / (2 - κ)

variable {a b κ : ℝ}

theorem exponent_pos (h : κ < 2) : 0 < exponent κ :=
  div_pos (by norm_num) (sub_pos.mpr h)

theorem exponent_strictMono (hb : b < 2) (h : a < b) :
    exponent a < exponent b :=
  div_lt_div_of_pos_left (by norm_num) (sub_pos.mpr hb) (sub_lt_sub_left h _)

theorem exponent_mono (hb : b < 2) (h : a ≤ b) :
    exponent a ≤ exponent b :=
  div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hb) (sub_le_sub_left h _)

theorem exponent_mul (h : κ < 2) : exponent κ * (2 - κ) = 4 :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem two_lt_exponent (h₁ : 0 < κ) (h₂ : κ < 2) : 2 < exponent κ := calc
  2 = exponent 0 := by norm_num [exponent]
  _ < exponent κ := exponent_strictMono h₂ h₁

theorem exponent_le (h₁ : 0 < κ) (h₂ : κ ≤ 1) :
    exponent κ ≤ 2 + 2 * κ := by
  apply (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_lt h₂ (by norm_num : (1 : ℝ) < 2)))).mpr
  nlinarith only [mul_nonneg h₁.le (sub_nonneg.mpr h₂)]

theorem exponent_cont (h : κ < 2) : ContinuousAt exponent κ :=
  continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr h).ne'

theorem exponent_contOn (hb : b < 2) : ContinuousOn exponent (Icc a b) :=
  fun _ hx => (exponent_cont (hx.2.trans_lt hb)).continuousWithinAt

theorem exponent_exists_tolerance {O : Set ℝ} (hO : O ∈ 𝓝 (exponent κ))
    (hκ : κ < 2) {D : ℝ} (hD : 0 < D) :
    ∃ δ ∈ Ioo 0 D, Icc (exponent (κ - δ)) (exponent (κ + δ)) ⊆ O := by
  obtain ⟨r, hr, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((exponent_cont hκ).preimage_mem_nhds hO)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (lt_min hD (lt_min hr (sub_pos.mpr hκ)))
  obtain ⟨hD', hδ'⟩ := lt_min_iff.mp hδ'
  obtain ⟨hr', hκ'⟩ := lt_min_iff.mp hδ'
  refine ⟨δ, ⟨hδ, hD'⟩, ?_⟩
  intro y hy
  have hab : κ - δ ≤ κ + δ := by linarith only [hδ]
  have hb : κ + δ < 2 := by linarith only [hκ']
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab (exponent_contOn hb) hy
  apply hsub
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith only [hx.1, hr'], by linarith only [hx.2, hr']⟩

/-- Shrink and pass from an open interval of model rates to an open
interval of exponents. For any target subinterval we can select a rate
such that with arbitrarily small tolerance the predicted range of both
profile exponent and invariant lies inside that target subinterval. -/
theorem exists_interval (hab : a < b) {K : ℝ}
    (h : ∀ κ ∈ Ioo a b, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ K) :
    ∃ x y, 2 < x ∧ x < y ∧ y ≤ 2 + 2 * K ∧
      ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ Ioo x y →
        ∃ κ ∈ Ioo a b, ∀ D : ℝ, 0 < D →
          ∃ δ ∈ Ioo 0 D, Icc (exponent (κ - δ)) (exponent (κ + δ)) ⊆ O := by
  obtain ⟨a', ha, ha'b⟩ := exists_between hab
  obtain ⟨b', hab', hb⟩ := exists_between ha'b
  obtain ⟨hb₀, hb₁, hbK⟩ := h b' ⟨ha.trans hab', hb⟩
  have hb₂ := hb₁.trans_lt (by norm_num : (1 : ℝ) < 2)
  have ha₂ := hab'.trans hb₂
  refine ⟨_, _, two_lt_exponent (h a' ⟨ha, ha'b⟩).1 ha₂,
    exponent_strictMono hb₂ hab', ?_, ?_⟩
  · linarith only [exponent_le hb₀ hb₁, hbK]
  rintro O ho ⟨z, hz⟩ hsub
  obtain ⟨κ, hκ, rfl⟩ := intermediate_value_Ioo hab'.le (exponent_contOn hb₂) (hsub hz)
  exact ⟨κ, ⟨ha.trans hκ.1, hκ.2.trans hb⟩, fun _ => exponent_exists_tolerance
    (ho.mem_nhds hz) (hκ.2.trans hb₂)⟩

/-! ## Clock comparisons -/

private theorem clock_exp (hk : κ < 2) (u : ℝ) :
    Real.exp (4 * u) = Real.exp ((2 - κ) * u) ^ exponent κ := by
  rw [← Real.exp_mul, mul_comm _ (exponent κ), ← mul_assoc, exponent_mul hk]

private theorem clock_coeff {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (d : ℝ) :
    C ^ d * ρ ^ (-d) = (C / ρ) ^ d := by
  rw [Real.rpow_neg hρ.le, Real.div_rpow hC hρ.le, div_eq_mul_inv]

theorem curvature_upper_of_clock {C ρ u : ℝ} (hk : κ < 2) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (h : ρ ≤ C * Real.exp (-(2 - κ) * u)) :
    Real.exp (4 * u) ≤ C ^ exponent κ * ρ ^ (-exponent κ) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h
  rw [clock_exp hk, clock_coeff hC hρ]
  exact Real.rpow_le_rpow (Real.exp_pos _).le ((le_div_iff₀' hρ).mpr h) (exponent_pos hk).le

theorem curvature_lower_of_clock {C ρ u : ℝ} (hk : κ < 2) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (h : C * Real.exp (-(2 - κ) * u) ≤ ρ) :
    C ^ exponent κ * ρ ^ (-exponent κ) ≤ Real.exp (4 * u) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  rw [clock_exp hk, clock_coeff hC hρ]
  exact Real.rpow_le_rpow (div_nonneg hC hρ.le) ((div_le_iff₀' hρ).mpr h) (exponent_pos hk).le

theorem exponent_le_of_growth {c C d ν : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), c * ρ ^ (-ν) ≤ C * ρ ^ (-d)) :
    ν ≤ d := by
  by_contra! hd
  have hd' : 0 < -d - -ν := sub_pos.mpr (neg_lt_neg hd)
  have ht : Tendsto (fun ρ : ℝ => C * ρ ^ (-d - -ν)) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ρ : ℝ => C * ρ ^ (-d - -ν)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hd'.le))
    simpa only [Real.zero_rpow hd'.ne', mul_zero] using hcont.tendsto
  obtain ⟨ρ, hρ, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and (h.and
    ((ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)))).exists
  apply h₂.not_ge
  rw [Real.rpow_sub hρ, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hρ _)).mpr h₁

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
