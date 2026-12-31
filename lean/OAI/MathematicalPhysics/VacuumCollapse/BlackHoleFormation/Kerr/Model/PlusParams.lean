module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Kerr parameters and outer-horizon constants
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
public section

open SmoothBranching
open scoped SmoothBranching.RealArith

open scoped Matrix ContDiff

variable {p z : V 4}

lemma spinSq_eq (p : V 4) : spinSq p = rad (spin p) ^ 2 := (rad_sq _).symm

lemma rad_spin_le (p : V 4) : rad (spin p) ≤ 2 * ‖p‖ := by
  refine (rad_le _).trans (mul_le_mul ?_ (norm_sp_le p) (norm_nonneg _) zero_le_two)
  rw [Real.sqrt_le_iff]
  norm_num

lemma v_sq (hz : x z < 2) (p : V 4) :
    v p z ⬝ᵥ v p z = spinSq p - μ p z ^ 2 := by
  rw [v, cross_dot_cross, ang_dot hz, mul_one, dotProduct_comm (ang z) (spin p),
    spinSq, μ, pow_two]

lemma ang_dot_v (p z : V 4) : ang z ⬝ᵥ v p z = 0 := dot_cross_self ..

lemma A_eq (hz : x z < 2) (p : V 4) :
    A p (x z) = q p z + x z ^ 2 * (v p z ⬝ᵥ v p z) := by
  rw [v_sq hz, A, q, c]
  rarith

/-! ## Horizon constants -/

lemma rPlus_zero : rPlus 0 = 2 := by
  rw [rPlus, mass_zero, spinSq_zero, one_pow, sub_zero, Real.sqrt_one, one_add_one_eq_two]

lemma xPlus_zero : xPlus 0 = 1/2 := by rw [xPlus, rPlus_zero, one_div]

lemma omega_zero : omega 0 = 0 := by rw [omega, spin_zero, smul_zero]

lemma kappa_zero : kappa 0 = 1/4 := by
  rw [kappa, rPlus_zero, mass_zero, spinSq_zero, add_zero, show (2:ℝ)^2 = 4 by rarith]
  rarith

variable (hp : ‖p‖ < 1/100)
include hp

private lemma discr_lb : 97/100 < mass p ^ 2 - spinSq p := by
  rarith [spinSq_lt hp, (mass_mem hp).1, (mass_mem hp).1 * (mass_pos hp)]

lemma subextremal : 0 < mass p ^ 2 - spinSq p := by rarith [discr_lb hp]

lemma rPlus_sq : (rPlus p - mass p)^2 = mass p ^ 2 - spinSq p := by
  rw [rPlus, add_sub_cancel_left, Real.sq_sqrt (subextremal hp).le]

lemma rPlus_bounds : 197/100 < rPlus p ∧ rPlus p < 202/100 := by
  have lb : 98/100 < √(mass p ^ 2 - spinSq p) := by
    apply (Real.lt_sqrt (by rarith)).mpr
    rarith [discr_lb hp]
  have ub : √(mass p ^ 2 - spinSq p) ≤ mass p := Real.sqrt_le_iff.mpr
    ⟨(mass_pos hp).le, sub_le_self _ (spinSq_nonneg p)⟩
  rw [rPlus]
  exact ⟨by rarith [lb, (mass_mem hp).1], by rarith [ub, (mass_mem hp).2]⟩

lemma rPlus_pos : 0 < rPlus p := by rarith [(rPlus_bounds hp).1]

lemma xPlus_pos : 0 < xPlus p := inv_pos.mpr (rPlus_pos hp)

lemma xPlus_bounds : 49/100 < xPlus p ∧ xPlus p < 51/100 := by
  rw [xPlus, ← one_div, lt_div_iff₀ (rPlus_pos hp), div_lt_iff₀ (rPlus_pos hp)]
  exact ⟨by rarith [(rPlus_bounds hp).2], by rarith [(rPlus_bounds hp).1]⟩

lemma xPlus_mem : xPlus p ∈ band :=
  ⟨by rarith [(xPlus_bounds hp).1], by rarith [(xPlus_bounds hp).2]⟩

lemma xPlus_mul : xPlus p * rPlus p = 1 := inv_mul_cancel₀ (rPlus_pos hp).ne'

lemma plus_add_pos : 0 < rPlus p ^ 2 + spinSq p :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (rPlus_pos hp)) (spinSq_nonneg p)

lemma plus_add_eq : rPlus p ^ 2 + spinSq p = 2 * mass p * rPlus p := by
  rarith [rPlus_sq hp]

lemma plus_A : A p (xPlus p) = xPlus p ^ 2 * (rPlus p ^ 2 + spinSq p) := by
  rw [A, mul_add, ← mul_pow, xPlus_mul hp, one_pow]

lemma D_plus : D p (xPlus p) = 0 := by
  rw [D, plus_A hp, plus_add_eq hp]
  rarith [(xPlus_mul hp) * (mass p * xPlus p)]

lemma P_plus : P p (xPlus p) = 0 := by rw [P, D_plus hp, mul_zero]

lemma plus_spinSq : xPlus p * spinSq p = 2 * mass p - rPlus p := by
  rarith [(plus_add_eq hp) * xPlus p, (xPlus_mul hp) * (2 * mass p - rPlus p)]

lemma omega_eq : omega p = (xPlus p ^ 2 / A p (xPlus p)) • spin p := by
  rw [plus_A hp, ← div_div, div_self (sq_pos_of_pos (xPlus_pos hp)).ne', one_div, omega]

lemma kappa_mul_A : kappa p * A p (xPlus p) = xPlus p ^ 2 * (rPlus p - mass p) := by
  rw [plus_A hp, mul_left_comm, kappa, div_mul_cancel₀ _ (plus_add_pos hp).ne']

lemma kappa_bounds : 1/5 < kappa p ∧ kappa p < 3/10 := by
  obtain ⟨ml, mu⟩ := mass_mem hp
  obtain ⟨rl, ru⟩ := rPlus_bounds hp
  rw [kappa, lt_div_iff₀ (plus_add_pos hp), div_lt_iff₀ (plus_add_pos hp), plus_add_eq hp]
  exact ⟨by rarith [mu, rl, mu * (rPlus_pos hp)], by rarith [ml, ru, ml * (rPlus_pos hp)]⟩

lemma kappa_pos : 0 < kappa p := by rarith [(kappa_bounds hp).1]

lemma contDiffAt_rPlus : ContDiffAt ℝ ∞ rPlus p :=
  contDiff_mass.contDiffAt.add
    (((contDiff_mass.pow 2).sub contDiff_spinSq).contDiffAt.sqrt (subextremal hp).ne')

lemma contDiffAt_xPlus : ContDiffAt ℝ ∞ xPlus p :=
  (contDiffAt_rPlus hp).inv (rPlus_pos hp).ne'

lemma contDiffAt_omega : ContDiffAt ℝ ∞ omega p :=
  ((((contDiffAt_rPlus hp).pow 2).add contDiff_spinSq.contDiffAt).inv
    (plus_add_pos hp).ne').smul contDiff_spin.contDiffAt

lemma contDiffAt_kappa : ContDiffAt ℝ ∞ kappa p :=
  ((contDiffAt_rPlus hp).sub contDiff_mass.contDiffAt).div
    (((contDiffAt_rPlus hp).pow 2).add contDiff_spinSq.contDiffAt)
    (plus_add_pos hp).ne'

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
