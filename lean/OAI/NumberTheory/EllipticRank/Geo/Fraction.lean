module

public import OAI.NumberTheory.EllipticRank.Geo.Rise
public import OAI.NumberTheory.EllipticRank.Housing.Rate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Housing

namespace Stage

variable (p : Stage)

/-- Amplification array rows. -/
def rows : ℕ := p.A^64

/-- Desired packing multiplicity for tail after the head. -/
def pack : ℕ := p.n^130

@[scoped lcash_rule lhs] theorem cast_rows : (p.rows : ℝ) = (p.A : ℝ)^64 := Nat.cast_pow _ _
@[scoped lcash_rule lhs] theorem cast_pack : (p.pack : ℝ) = p.N^130 := Nat.cast_pow _ _

theorem rows_pos : 0 < p.rows := by grows
theorem pack_pos : 0 < p.pack := by grows

end Stage
namespace Rise

open scoped Stage Shape
variable {p : Stage} (r : Rise p)

/-- Target coverage. -/
def beta := r.alpha - 1/(p.A : ℝ)^40

/-- Amplification array columns. -/
def cols := ⌊r.beta * p.rows⌋₊

/-- Output palette rows (within a block for amplification). -/
def R := ⌊(2:ℝ) * r.I / p.rows⌋₊

/-- Input palette columns. -/
def C := ⌊(r.R : ℝ) / (1+r.t)^8⌋₊

/-- Head column count. -/
def good := r.cols * r.C

theorem beta_le : r.beta ≤ r.alpha := sub_le_self _ (by grows)

@[scoped lcash_rule] theorem beta_rule : 1/8 ≤ r.beta ∧ r.beta ≤ 1 := by
  refine ⟨?_,r.beta_le.trans r.alpha_rule.2⟩
  have : 1/(p.A : ℝ)^40 ≤ 1/8 := by grows
  unfold beta; cash only [this,r.alpha_rule]

theorem cols_le : r.cols ≤ r.beta * p.rows := Nat.floor_le (by grows)

theorem cols_close : Close (1/(p.A : ℝ)^39) (r.cols : ℝ) (r.alpha*p.rows) := by
  have hb : Close (8/(p.A : ℝ)^40) r.beta r.alpha := by
    apply Close.of_abs (by grows) (by grows) (by grows)
    rw [beta,sub_sub_cancel_left,abs_neg,abs_of_nonneg (by grows)]
    cash only [r.alpha_rule,p.A_pos']
  have hc : Close (1/(p.A : ℝ)^40) (r.cols : ℝ) (r.beta*p.rows) :=
    Close.floor (by grows) (by grows) (by grows)
  exact (hc.trans (hb.mul_right (by grows))).widen (by grows)

@[scoped lcash_rule] theorem cols_rule : factor2 r.cols (r.alpha*p.rows) :=
  r.cols_close.coarse (by grows)

theorem R_le : (r.R : ℝ) ≤ 2*r.I/p.rows := Nat.floor_le (by grows)

theorem R_close : Close (p.e.s^500) (r.R : ℝ) (2*r.I/p.rows) :=
  Close.floor (by grows) (by grows) (by grows)

@[scoped lcash_rule] theorem R_rule : factor2 r.R ((2:ℝ)*r.I/p.rows) :=
  r.R_close.coarse (by grows)

theorem C_le : (r.C : ℝ) ≤ r.R/(1+r.t)^8 := Nat.floor_le (by grows)

theorem C_close : Close (p.e.s^500) (r.C : ℝ) (r.R/(1+r.t)^8) :=
  Close.floor (by grows) (by grows) (by grows)

@[scoped lcash_rule] theorem C_rule : factor2 r.C (r.R/(1+r.t)^8) :=
  r.C_close.coarse (by grows)

theorem palette_le : r.C * (1+r.t)^8 ≤ r.R := (le_div_iff₀ (by grows)).mp r.C_le

theorem cols_pos : 0 < r.cols := by grows
theorem R_pos : 0 < r.R := by grows
theorem C_pos : 0 < r.C := by grows

theorem rows_fit : p.rows * r.R ≤ 2*r.I := by
  rw [mul_comm]; exact_mod_cast (le_div_iff₀ (by grows)).mp r.R_le

theorem R_fit : r.R ≤ 2*r.I :=
  (Nat.le_mul_of_pos_left _ p.rows_pos).trans r.rows_fit

private theorem target :
    r.dst.price/r.src.price * r.I =
    (r.alpha*p.rows) * ((2*r.I/p.rows) / (1+r.t)^8) := by
  have hn : (p.rows : ℝ) ≠ 0 := by grows
  rw [r.price_ratio]
  field_simp

theorem good_close :
    Close (1/(p.A : ℝ)^38) (r.good : ℝ) (r.dst.price/r.src.price * r.I) := by
  rw [target, good,Nat.cast_mul]
  exact (r.cols_close.mul (r.C_close.trans (r.R_close.div_right (by grows)))).widen (by grows)

theorem good_le' :
    (r.good : ℝ) ≤ r.dst.price/r.src.price * r.I := by
  rw [target,good,Nat.cast_mul]
  exact mul_le_mul (r.cols_le.trans (mul_le_mul_of_nonneg_right r.beta_le (by grows)))
    (r.C_le.trans (div_le_div_of_nonneg_right r.R_le (by grows))) (by grows) (by grows)

theorem good_fit : r.good ≤ r.I := by
  have : (r.good : ℝ) ≤ r.I := r.good_le'.trans (mul_le_of_le_one_left (by grows) r.charge_le)
  exact_mod_cast this

theorem C_fit : r.C ≤ r.I :=
  (Nat.le_mul_of_pos_left _ r.cols_pos).trans r.good_fit

/-- Head share of source price matches target price. -/
theorem good_price :
    Close (1/(p.A : ℝ)^38) (r.good / (r.I : ℝ) * r.src.price) r.dst.price := by
  have h := (r.good_close.div_right (show (0:ℝ) ≤ r.I by grows)).mul_right r.src.price_pos.le
  rw [mul_div_cancel_right₀ _ (by grows),div_mul_cancel₀ _ r.src.price_pos.ne'] at h
  exact h

/-- Tail fits into source alphabet with this multiplicity. -/
theorem pack : p.pack * (r.I - r.good) ≤ r.I := by
  suffices hd : p.pack * ((r.I : ℝ) - r.good) ≤ r.I by
    rw [←Nat.cast_sub r.good_fit] at hd
    exact_mod_cast hd
  have ha := r.good_close.down.lower
  have hb : 1/(p.A : ℝ)^38 ≤ 1/(p.pack : ℝ)/2 := by grows
  have hc : 1/p.N^138 ≤ 1/(p.pack : ℝ)/2 := by grows
  have hd : 1-1/(p.pack : ℝ) ≤ (1-1/(p.A : ℝ)^38)*(r.dst.price/r.src.price) := by
    cash only [r.charge,r.charge_le,hb,hc,p.A_pos']
  have he := (mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ r.I by grows))
  rw [mul_assoc] at he
  have hf := he.trans ha
  cash only [hf,p.pack_pos]

end Rise
end OAI.NumberTheory.EllipticRank.Geo
