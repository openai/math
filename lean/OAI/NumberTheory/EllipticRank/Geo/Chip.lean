module

public import OAI.NumberTheory.EllipticRank.Geo.Shape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Stage
variable (p : Stage)

def chip : ℝ := Real.log 2 / p.e.d

def path (k : ℕ) := (k : ℝ) * p.chip

/-- Doubling factor per ballast dimension, for k bits. -/
def q (k : ℕ) := Real.exp (p.path k)

/-- Contribution of count k to level parameter. -/
def x (k : ℕ) := p.q k - 1

/-- Amount count k subtracts from width parameter. -/
def y (k : ℕ) := 1 - Real.exp (-p.path k)

/-- Centering offset for shared bits, with catalyst buffer. -/
def ox := p.path p.w - 20 * p.path p.cat

/-- Bias to secure a narrow positive defect and tune lane losses. -/
def bias := 2 * p.path p.w * p.path p.marker + 1 / p.N^186

def oy := p.ox - p.bias

@[scoped lcash_rule lhs] theorem chip_eq : p.chip = Real.log 2 / p.e.d := rfl
@[scoped lcash_rule lhs] theorem path_eq (k) : p.path k = (k : ℝ) * p.chip := rfl

theorem chip_pos : 0 < p.chip := by grows
theorem path_nn (k) : 0 ≤ p.path k := by grows

variable (k l : ℕ)
@[simp] theorem path_zero : p.path 0 = 0 := by simp [path]
@[simp] theorem q_zero : p.q 0 = 1 := by simp [q]
@[simp] theorem x_zero : p.x 0 = 0 := by simp [x]
@[simp] theorem y_zero : p.y 0 = 0 := by simp [y]

theorem path_add : p.path (k+l) = p.path k + p.path l := by simp [path,add_mul]

theorem q_add : p.q (k+l) = p.q k * p.q l := by simp [q,path_add,Real.exp_add]

theorem q_pow : p.q k ^ p.e.d = (2 : ℝ)^k := by
  have he : p.e.d * p.path k = k * Real.log 2 := by
    rw [path,chip,mul_left_comm,mul_div_cancel₀ _ (by grows)]
  rw [q,←Real.exp_nat_mul,he,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem y_eq : p.y k = 1 - (p.q k)⁻¹ := by rw [y,q,Real.exp_neg]

theorem x_add : p.x (k+l) = p.x k + p.q k * p.x l := by unfold x; rw [q_add]; ring

theorem y_add : p.y (k+l) = p.y k + (p.q k)⁻¹ * p.y l := by
  simp only [y_eq,q_add,mul_inv_rev]
  ring

theorem x_lo : p.path k ≤ p.x k := le_sub_iff_add_le.mpr (Real.add_one_le_exp _)

theorem y_hi : p.y k ≤ p.path k := by
  unfold y; linarith [Real.add_one_le_exp (-p.path k)]

theorem x_nn : 0 ≤ p.x k := (p.path_nn k).trans (p.x_lo k)

theorem y_nn : 0 ≤ p.y k := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.path_nn k)))

theorem q_pos : 0 < p.q k := Real.exp_pos _

theorem qy : p.q k * p.y k = p.x k := by rw [y_eq,mul_sub,mul_inv_cancel₀ (p.q_pos k).ne', mul_one,x]

/-- For cancellation of same-hue square terms in defect. -/
theorem collision : p.x k - p.y k = p.x k * p.y k := by
  calc
    _ = p.q k * p.y k - p.y k := by rw [qy]
    _ = _ := by rw [x]; ring

@[scoped lcash_rule] theorem logtwo : (1:ℝ)/2 < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨by grows,by grows⟩

theorem x_close (hk : k ≤ p.spec) : |p.x k - p.path k| ≤ p.path k ^ 2 :=
  Real.abs_exp_sub_one_sub_id_le (by grows [hk])

theorem y_close (hk : k ≤ p.spec) : |p.y k - p.path k| ≤ p.path k ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -p.path k) (by grows [hk])
  unfold y; cash only [h]

-- Cheap automatic coarse estimates.
@[scoped lcash_rule] theorem x_rule :
    p.path k ≤ p.x k ∧ (p.spec < k ∨ p.x k ≤ 2 * p.path k) := by
  refine ⟨p.x_lo k, (lt_or_ge _ _).imp_right fun hk => ?_⟩
  have hh : p.path k ^ 2 ≤ p.path k := by grows [hk]
  cash only [p.x_close k hk, hh]

@[scoped lcash_rule lhs] theorem y_rule :
    p.y k ≤ p.path k ∧ 0 ≤ p.y k ∧ (p.spec < k ∨ p.path k/2 ≤ p.y k) := by
  refine ⟨p.y_hi k,p.y_nn k,(lt_or_ge _ _).imp_right fun hk => ?_⟩
  have hh : p.path k ^ 2 ≤ p.path k/2 := by grows [hk]
  cash only [p.y_close k hk, hh]

@[scoped lcash_rule lhs] theorem q_x :
    p.q k = 1 + p.x k ∧ 1 ≤ p.q k := by
  have hn := p.x_nn k
  unfold x at *
  constructor <;> cash only [hn]

theorem bias_pos : 0 < p.bias := by grows unfold [bias]

@[scoped lcash_rule lhs] theorem bias_eq :
    p.bias = 2 * p.path p.w * p.path p.marker + 1 / p.N^186 := rfl

theorem ox_le : p.ox ≤ p.path p.w := by
  rw [ox]; exact sub_le_self _ (by grows)

theorem oy_le : p.oy ≤ p.ox := sub_le_self _ p.bias_pos.le

theorem ox_small : |p.ox - p.path p.w| ≤ 30 * p.path p.cat := by
  rw [ox]; cash only [p.path_nn p.cat]

theorem oy_small : |p.oy - p.path p.w| ≤ 30 * p.path p.cat := by
  have hb : p.bias ≤ p.path p.cat := by grows
  rw [oy,ox]; cash only [hb,p.bias_pos,p.path_nn p.cat]

@[scoped lcash_rule lhs] theorem ox_rule :
    p.ox ≤ p.path p.w ∧ 0 < p.ox :=
  ⟨p.ox_le, by grows [p.ox_small]⟩

@[scoped lcash_rule lhs] theorem oy_rule :
    p.oy ≤ p.path p.w ∧ 0 < p.oy :=
  ⟨p.oy_le.trans p.ox_le, by grows [p.oy_small]⟩

end Stage
end OAI.NumberTheory.EllipticRank.Geo
