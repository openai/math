module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Launch prices

For `price`, write `open scoped ADS.Launch.Price`.

* Unfold launch scales.
* In the sparse regime tell `price` about the budgets `bh b0 b1 bM`.
  The rules assert the scale is a budget-unit but raising it to
  `S 201` (a slow infinite slot) is below budget; this works for
  most purposes including arbitrary-power gaps between launch scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

public section

section
namespace Price
open scoped Ultra.Auction

open Ultra

attribute [scoped price_def] r0 r1 r2

/-- The hint pattern for polynomial budgets. -/
theorem hint {R H : Hy ℝ} (hr : Ev (0 < R)) (hs : R ≺ 1) (hi : 1 ≺ H)
    (hp : Ev (0 < H)) :
    R ≐[Budget.poly 0 R⁻¹] 1 ∧ R ^ H ≺[Budget.poly 0 R⁻¹] 1 := by
  have hg : Huge 0 R⁻¹ := by
    intro x hx
    obtain ⟨a, ha⟩ := std_zero_iff.mp hx
    aprice [hr, hs, ha]
  constructor
  · aprice [hg.same_poly, hr]
  · rw [hg.strict_poly_iff]
    intro x hx
    obtain ⟨a, ha⟩ := std_zero_iff.mp hx
    aprice [hr, hs, hi, hp, ha]

@[scoped price_rule w]
theorem hint_w [Request] [Design] [Moment] (p : V 4) :
    m ≤ w p ∧ |u p| ≤ w p ∧ w p ≤ m + |u p| := by
  refine ⟨m_le_w p, abs_u_le_w p, Real.sqrt_le_iff.mpr
    ⟨add_nonneg m_pos.le (abs_nonneg _), ?_⟩⟩
  rw [add_sq, sq_abs]
  linarith only [mul_nonneg m_pos.le (abs_nonneg (u p))]

variable [Request] [Design] [Scene] [Sparse]

theorem hint201 {R : Hy ℝ} (hr : Ev (0 < R) ∧ R ≺ 1) :
    R ≐[Budget.poly 0 R⁻¹] 1 ∧ R ^ (S 201 : ℝ) ≺[Budget.poly 0 R⁻¹] 1 :=
  hint hr.1 hr.2 (by price []) (by price [])

@[scoped price_rule bh]
theorem hint_bh : h ≐[bh] 1 ∧ h ^ (S 201 : ℝ) ≺[bh] 1 :=
  hint201 (by price [])

@[scoped price_rule b0]
theorem hint_b0 : r0 ≐[b0] 1 ∧ r0 ^ (S 201 : ℝ) ≺[b0] 1 :=
  hint201 (by price [])

@[scoped price_rule b1]
theorem hint_b1 : r1 ≐[b1] 1 ∧ r1 ^ (S 201 : ℝ) ≺[b1] 1 :=
  hint201 (by price [])

@[scoped price_rule bM]
theorem hint_bM : M ≐[bM] 1 ∧ M ^ (S 201 : ℝ) ≺[bM] 1 :=
  hint201 (by price [])

end Price
end

open Ultra
open scoped Price

variable [Request] [Design] [Scene] [Sparse]

theorem bh_le_b0 : bh ≤ b0 := by price []
theorem b0_le_b1 : b0 ≤ b1 := by price []
theorem b1_le_bM : b1 ≤ bM := by price []

theorem r0_unit : r0 ≐[b0] 1 := Price.hint_b0.1
theorem r1_unit : r1 ≐[b1] 1 := Price.hint_b1.1
theorem r0_unit' : r0 ≐[b1] 1 := by price []

theorem deck_subset : Ev (deck ⊆ sparkSlab) := by
  have h : Ev (100 * r2 ≤ r0 / 10) := by price []
  exact h.mono fun g _ hp => ⟨hp.1.trans g, hp.2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
