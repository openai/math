module

public import OAI.NumberTheory.EllipticRank.Geo.Tuning
public import OAI.NumberTheory.EllipticRank.Geo.Hierarchy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Shape of a unit step. -/
@[ext] structure Rise (p : Stage) where
  src : Shape p
  dst : Shape p
  hue : Hue
  move : src.Move dst hue 1

/-- Lane palette size with b emitted bits in a block. -/
def Stage.width (p : Stage) (b : ℕ) : ℕ := 2^(p.cat + b)

namespace Rise

open scoped Stage Shape
variable {p : Stage} (r : Rise p)

def bit := r.src.n r.hue

/-- Relative rise in level parameter. -/
def t := p.q r.bit * p.x 1 / r.src.P

/-- Fractional decrease in width, also side length of normalized fuel box
(before trims or subdivision). -/
def u := (p.q r.bit)⁻¹ * p.y 1 / r.src.B
def h := 1 - r.u

/-- Palette size before doubling. -/
def I := p.width r.bit

/-- Target retention fraction. -/
def alpha := (r.h / (1+r.t))^p.e.d

theorem dst_bit : r.dst.n r.hue = r.bit + 1 := r.move.on

@[scoped lcash_rule lhs] theorem bit_bound : (r.bit : ℝ) ≤ p.spec := r.src.bound _

@[scoped lcash_rule] theorem t_rule :
    (1:ℝ) / (100 * p.e.d) ≤ r.t ∧ r.t ≤ 100 / p.e.d := by
  constructor <;> grows unfold [t]

@[scoped lcash_rule] theorem u_rule :
    (1:ℝ) / (100 * p.e.d) ≤ r.u ∧ r.u ≤ 100 / p.e.d := by
  constructor <;> grows unfold [u]

theorem t_pos : 0 < r.t := by grows
theorem u_pos : 0 < r.u := by grows

@[scoped lcash_rule] theorem h_rule : 1/2 ≤ r.h ∧ r.h ≤ 1 := by
  unfold h
  have : r.u ≤ 1/2 := by grows
  constructor <;> cash [r.u_pos]

theorem P_mul : (1+r.t) * r.src.P = r.dst.P := by
  rw [t,add_mul,one_mul,div_mul_cancel₀ _ r.src.P_pos.ne']; exact r.move.P_eq.symm

theorem B_mul : r.h * r.src.B = r.dst.B := by
  rw [h,u,sub_mul,one_mul,div_mul_cancel₀ _ r.src.B_pos.ne']; exact r.move.B_eq.symm

theorem h_eq : r.h = r.dst.B / r.src.B :=
  (eq_div_iff r.src.B_pos.ne').mpr r.B_mul

theorem alpha_pos : 0 < r.alpha := by grows unfold [alpha]

theorem price_ratio :
    r.dst.price / r.src.price = 2*r.alpha / (1+r.t)^8 := by
  have hp : r.src.P / r.dst.P = (1+r.t)⁻¹ := by
    rw [← r.P_mul]; field_simp [r.src.P_pos.ne']
  rw [r.move.ratio,alpha,pow_one,hp,← r.h_eq,pow_add,div_pow,inv_pow,inv_pow]
  ring

theorem charge : 1 - 1/p.N^138 ≤ r.dst.price / r.src.price :=
  sub_le_comm.mp (r.move.one_loss rfl)

theorem charge_le : r.dst.price / r.src.price ≤ 1 := (div_le_one r.src.price_pos).mpr r.move.price_le

@[scoped lcash_rule] theorem alpha_rule : 1/4 ≤ r.alpha ∧ r.alpha ≤ 1 := by
  constructor
  · have h1 : 1/2 ≤ r.dst.price / r.src.price :=
      le_trans (by
        have hz : 1/p.N^138 ≤ 1/2 := by grows
        cash only [hz]) r.charge
    rw [r.price_ratio] at h1
    have hs : 1 ≤ (1+r.t)^8 := one_le_pow₀ (by cash only [r.t_pos])
    rw [le_div_iff₀ (zero_lt_one.trans_le hs)] at h1
    generalize (1+r.t)^8 = z at hs h1
    cash only [h1,hs]
  · apply pow_le_one₀
    · grows
    · exact (div_le_one (by grows)).mpr (r.h_rule.2.trans (by cash only [r.t_pos]))

/-- Width/residual load identity. -/
theorem aspect : r.t / r.u =
    (r.src.B / r.src.P) * (p.q 1 * p.q r.bit^2) := by
  have hy : 0 < p.y 1 := by grows
  rw [t,u,←p.qy]
  field_simp [hy.ne',r.src.B_pos.ne',(p.q_pos r.bit).ne']

private theorem tinyq (k : ℕ) (hk : k ≤ p.spec) : p.q k ≤ 101/100 := by
  rw [(p.q_x k).1]
  have : p.x k ≤ 1/100 := by grows [hk]
  cash only [this]

theorem aspect_lo : 3/5 ≤ r.t / r.u := by
  rw [r.aspect]
  have h₁ : 3/5 ≤ r.src.B/r.src.P := by
    rw [le_div_iff₀ r.src.P_pos]
    cash only [r.src.B_rule,r.src.P_rule]
  exact le_trans h₁ (le_mul_of_one_le_right (by grows)
    (one_le_mul_of_one_le_of_one_le (p.q_x 1).2 (one_le_pow₀ (p.q_x r.bit).2)))

theorem aspect_hi : r.t / r.u ≤ 11/10 := by
  rw [r.aspect]
  trans 1 * (101/100 * (101/100)^2)
  · apply mul_le_mul
    · rw [div_le_one r.src.P_pos]
      exact r.src.B_le.trans r.src.P_ge
    · exact mul_le_mul (tinyq _ (by grows)) (pow_le_pow_left₀ (p.q_pos _).le
        (tinyq _ (by exact_mod_cast r.bit_bound)) _) (by grows) (by norm_num)
    · grows
    · norm_num
  · norm_num

theorem I_eq : (r.I : ℝ) = (2:ℝ)^p.cat * (2:ℝ)^r.bit := by
  rw [I,Stage.width,Nat.cast_pow,Nat.cast_ofNat,pow_add]

@[scoped lcash_rule] theorem I_reserve : 1/p.e.s^100000 ≤ (r.I : ℝ) := by
  rw [r.I_eq]
  exact p.cat_reserve.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

@[scoped lcash_rule lhs] theorem I_bound : (r.I : ℝ) ≤ p.e.zmin := by
  rw [I,Stage.width,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num) (show p.cat + r.bit ≤ p.e.d by grows)).trans p.lane_budget

theorem I_pos : 0 < r.I := by grows

/-- Laser assignment reserve (without phases). -/
theorem reserve :
    r.src.lanes / (r.I : ℝ) * (r.t/r.u)^p.e.d ≤ p.e.s^90000 * r.I := by
  rw [r.aspect,mul_pow,mul_pow,Stage.q_pow,pow_one,pow_right_comm,Stage.q_pow,
    div_mul_eq_mul_div,←mul_assoc]
  grows [r.src.lanes_load,r.I_eq,p.cat_reserve]

end Rise

namespace Shape
open scoped Stage

variable {p : Stage} (s : Shape p)

@[scoped lcash_rule lhs] theorem lanes_bound : (s.lanes : ℝ) ≤ p.e.zmin := by
  have hb : s.bits ≤ Hue.sum s.n := Nat.sub_le ..
  have he : Hue.sum s.n + 4*p.cat ≤ p.e.d := by unfold Hue.sum; grows
  rw [lanes,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num)
    ((Nat.add_le_add_right hb _).trans he)).trans p.lane_budget

end Shape

end OAI.NumberTheory.EllipticRank.Geo
