module

public import OAI.NumberTheory.EllipticRank.Geo.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Stage
variable (p : Stage)

theorem s_exp : p.e.s = Real.exp (-(p.N^40)) := rfl
theorem zmin_exp : p.e.zmin = Real.exp p.L := rfl
theorem M_exp : p.e.M = Real.exp (p.L^20) := rfl
theorem eps_exp : p.e.eps = Real.exp (-(p.L^30)) := rfl

@[scoped lcash_rule] theorem s_rule :
    0 < p.e.s ∧ p.e.s ≤ 1/p.L^100000 := by
  refine ⟨Real.exp_pos _,?_⟩
  rw [p.s_exp,Real.exp_neg,one_div]
  apply (inv_le_inv₀ (by positivity) (by grows)).mpr
  apply (pow_le_pow_left₀ p.L_pos.le p.compact 100000).trans
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows

@[scoped lcash_rule] theorem zmin_rule :
    1/p.e.s^100000 ≤ p.e.zmin := by
  rw [p.s_exp,p.zmin_exp,Real.exp_neg,inv_pow,one_div,inv_inv,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows

@[scoped lcash_rule] theorem M_rule :
    p.e.zmin^100000 ≤ p.e.M := by
  rw [p.zmin_exp,p.M_exp,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows

@[scoped lcash_rule] theorem eps_rule :
    0 < p.e.eps ∧ p.e.eps ≤ 1/p.e.M^100000 := by
  refine ⟨Real.exp_pos _,?_⟩
  rw [p.eps_exp,p.M_exp,Real.exp_neg,← Real.exp_nat_mul,one_div,
    inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _),Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows

@[scoped lcash_rule lhs] theorem margin_rule : p.e.margin = p.e.s^100 := rfl
@[scoped lcash_rule lhs] theorem dust_rule : p.e.dust = p.e.s^1000 := rfl
@[scoped lcash_rule lhs] theorem guard_rule : p.e.guard = p.e.s^5 := rfl
@[scoped lcash_rule lhs] theorem delta_rule : p.e.delta = p.e.eps * p.e.s^20 := rfl

theorem valid : p.e.Valid := by constructor <;> grows

/-- A useful inventory budget for large alphabets. -/
theorem grid_budget : (1/p.e.s^10000)^p.e.d ≤ p.e.zmin := by
  rw [p.s_exp,p.zmin_exp,Real.exp_neg,inv_pow,one_div,inv_inv,←Real.exp_nat_mul,
    ←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows

/-- Lane reserve. -/
theorem cat_reserve : 1 / p.e.s^100000 ≤ (2:ℝ)^p.cat := by
  rw [p.s_exp,Real.exp_neg,inv_pow,one_div,inv_inv]
  conv_rhs => rw [←Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  grows [show (1:ℝ)/2 ≤ Real.log 2 by grows]

theorem lane_budget : (2:ℝ)^p.e.d ≤ p.e.zmin :=
  (pow_le_pow_left₀ zero_le_two (by grows) p.e.d).trans p.grid_budget

end Stage
end OAI.NumberTheory.EllipticRank.Geo
