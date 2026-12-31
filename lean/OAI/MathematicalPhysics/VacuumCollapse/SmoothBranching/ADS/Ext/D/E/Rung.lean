module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Prices in the axial reduction

See ADS `dann`, "Prices and order of choices"; also F, D1 and H1.
Here we fix

* the frequency exponent `N` and interaction order `m_D`;
* the slots for intermediate factors in the frequency construction,
  and a hierarchy of rates in the spacetime variables;
* the geometric progression `p_j` of leaf prices in steps numbered
  `0` through `J` (`steps`), with a stopping rule so the end price
  `P = m_D p_J` is between `top` and twice `top`.

The interactions use many participants (`m_D`); this is important
because by the end of the axial reduction we also need to handle loads,
and the plan is to make `P` large for the exit requirements while
keeping even the final per-participant `p_J` far below a load cost.

We show that `J` stays below log-squared of the menu ratio.
This is used in the intermediate bounds, e.g. paying for frequency
separation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Rung

set_option autoImplicit false

public section
noncomputable section

variable [Request] [Design]

/-- Frequency exponent `N`, with base inverse band scale `δ⁻¹`. -/
abbrev freq : ℕ := c 13

/-- Interaction order `m_D`. -/
abbrev order : ℕ := 4 * c 14

variable [Forecast] (u : Menu)

/-! ## Rates

Charges in powers of the new frequency F. For instance a rate `r`
can be used for an arc estimate down from radius `F⁻ʳ`. The formulas
here serve to pin down the choices and also for slot arithmetic (`eprice`).
-/

/-- Intermediate exponents σ logⁿ(σ⁻¹), for small n. -/
abbrev interm (n : ℕ) : ℝ := (Real.log u.ratio)^n / u.ratio

/-- Budget in slow time and axial frequency. -/
abbrev tz : ℝ := (u.v 237 : ℝ) / u.ratio

/-- Narrow axial velocities. -/
abbrev narrow : ℝ := 1 / u.v 241

/-- Clock parameter L₀. -/
abbrev clock : ℝ := 1 / u.v 241.05

/-- Spatial and pulse budget within normalized patches. -/
abbrev band : ℝ := 1 / u.v 241.1

/-- Margins in the budgets. -/
abbrev buffer : ℝ := 1 / u.v 241.3

/-- Blanks, before control in the axial reduction. -/
abbrev blank : ℝ := 1 / u.v 242

/-- Pulse slots. -/
abbrev pulse : ℝ := 1 / u.v 242.4

/-- Spatial pad. -/
abbrev pad : ℝ := 1 / u.v 242.7

abbrev dayX (j : ℝ) : ℝ := 0.9 * band u + j * buffer u
abbrev dayT (j : ℝ) : ℝ := 0.9 * tz u + j * buffer u

/-! ## The price ladder -/

/-- Step ratio `1 + 0.01/m_D`. -/
abbrev factor : ℝ := 1 + 0.01 / order

/-- Leaf price of step j. -/
def fee (j : ℕ) : ℝ := u.v 233.5 * factor^j

/-- Aim for ~100 times next year's P₁ (based on just the current menu). -/
abbrev top : ℝ := 1e49 * u.ratio * u.v 234.5

theorem fee_zero : fee u 0 = u.v 233.5 := by
  rw [fee, pow_zero, mul_one]

theorem fee_succ (j : ℕ) : fee u (j+1) = fee u j * factor := by
  rw [fee, pow_succ, ← mul_assoc]
  rfl

omit [Forecast] in
theorem factor_one : 1 < factor := by eprice []

private theorem seed_large : (1 : ℝ) < u.v 233.5 :=
  Nat.one_lt_cast.mpr (u.one_lt (by decide +kernel))

private theorem base_pos : (0 : ℝ) < u.v 233.5 :=
  zero_lt_one.trans (seed_large u)

theorem fee_strictMono : StrictMono (fee u) :=
  fun _ _ h => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ factor_one h) (base_pos u)

theorem seed_le (j : ℕ) : u.v 233.5 ≤ fee u j :=
  (fee_zero u).symm.le.trans ((fee_strictMono u).monotone (Nat.zero_le _))

theorem fee_pos (j : ℕ) : 0 < fee u j :=
  (base_pos u).trans_le (seed_le u j)

omit [Forecast] in
private theorem log_factor : 1 / (200 * order : ℝ) ≤ Real.log factor := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans factor_one))
  rw [Real.log_inv] at h
  eprice [h]

omit [Forecast] in
private theorem order_one : (1 : ℝ) < order := by eprice []

private theorem cross : top u ≤ order * fee u ⌊(Real.log u.ratio)^2⌋₊ := by
  have h : (u.ratio : ℝ)^2 ≤ factor ^ ⌊(Real.log u.ratio)^2⌋₊ := by
    eprice [log_factor]
  calc
    _ ≤ (u.ratio : ℝ)^2 := by eprice []
    _ ≤ _ := (h.trans (le_mul_of_one_le_left
      (pow_pos (zero_lt_one.trans factor_one) _).le (seed_large u).le)).trans
      (le_mul_of_one_le_left (fee_pos u _).le order_one.le)

private theorem stops : ∃ j, top u ≤ order * fee u j :=
  ⟨_, cross u⟩

/-- Last step J in this reduction. -/
def steps : ℕ := Nat.find (stops u)

theorem steps_bound : steps u ≤ (Real.log u.ratio)^2 :=
  (Nat.cast_le.mpr (Nat.find_min' (stops u) (cross u))).trans
    (Nat.floor_le (sq_nonneg _))

theorem top_le : top u ≤ order * fee u (steps u) :=
  Nat.find_spec (stops u)

theorem steps_pos : 0 < steps u := by
  refine Nat.pos_of_ne_zero (fun h => ?_)
  have h' := top_le u
  rw [h, fee_zero] at h'
  exact (not_le.mpr (by eprice [])) h'

theorem le_top {j : ℕ} (hj : j ≤ steps u) : order * fee u j ≤ 2 * top u := by
  apply (mul_le_mul_of_nonneg_left ((fee_strictMono u).monotone hj) (Nat.cast_nonneg _)).trans
  let ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (steps_pos u).ne'
  have h : order * fee u k < top u :=
    lt_of_not_ge (Nat.find_min (stops u) (show k < steps u from hk.symm ▸ Nat.lt_succ_self k))
  rw [hk, fee_succ, ← mul_assoc, mul_comm 2]
  exact mul_le_mul h.le (by eprice []) (zero_lt_one.trans factor_one).le
    ((mul_nonneg (Nat.cast_nonneg _) (fee_pos u k).le).trans h.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Rung
