module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Offer

import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical choices. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith FundamentalCurve.Toric
variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}

namespace Dial

def floor (σ : Shirt Y G) (p q : Nat.Primes) (l : ℝ) :=
  (max (10^12) (max σ.g (max (σ.g/l) (max (logPrime p) (max (logPrime q) (max (1+σ.rate l) (logFee l)))))))

variable {s : Spin}

structure Mix (σ : Shirt Y G) (p q : Nat.Primes) (s : Spin) where
  ok : s.OK
  g : 0 < σ.g
  l : ℝ
  lp : 0 < l
  length : l ≤ L
  small : l ≤ 1
  high : floor σ p q l ≤ s.u

namespace Mix

variable {σ : Shirt Y G} {p q : Nat.Primes} (m : Mix σ p q s)

def D (s : Spin) : ℝ := s.d*(s.A:ℝ)
def E := Real.exp m.l
def y := σ.g/m.l/s.u^20
def x (s : Spin) := 1/s.u^10

include m

lemma high' : 10^12 ≤ s.u ∧ σ.g ≤ s.u ∧ σ.g/m.l ≤ s.u ∧
    logPrime p ≤ s.u ∧ logPrime q ≤ s.u ∧ 1+σ.rate m.l ≤ s.u ∧ logFee m.l ≤ s.u := by
  simpa only [floor,max_le_iff] using m.high

lemma big : 10^12 ≤ s.u := m.high'.1
lemma up : 0 < s.u := zero_lt_two.trans_le m.ok.u
lemma one : 1 ≤ s.u := by linarith [m.ok.u]
lemma pow {n : ℕ} (h : 1 ≤ n) : 10^12 ≤ s.u^n :=
  m.big.trans (le_self_pow₀ m.one (by omega))

lemma d : (1:ℝ) ≤ s.d := by exact_mod_cast m.ok.d

lemma den : 1 ≤ D s := one_le_mul_of_one_le_of_one_le m.d (by linarith [m.ok.A])

lemma dp : 0 < D s := zero_lt_one.trans_le m.den

lemma ep : 0 < m.E := Real.exp_pos _
lemma e3 : m.E ≤ 3 := (Real.exp_le_exp.mpr m.small).trans Real.exp_one_lt_three.le

lemma yp : 0 < m.y := div_pos (div_pos m.g m.lp) (pow_pos m.up _)

lemma yp19 : m.y ≤ 1/s.u^19 :=
  calc
    _ ≤ s.u/s.u^20 := div_le_div_of_nonneg_right m.high'.2.2.1 (pow_pos m.up _).le
    _ = _ := by field_simp [m.up.ne']

lemma xp : 0 < x s := one_div_pos.mpr (pow_pos m.up _)
lemma x1 : x s ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ m.one) |>.trans (by norm_num)

lemma ease : m.E*m.y ≤ x s/8 := by
  calc
    _ ≤ 3*(1/s.u^19) := mul_le_mul m.e3 m.yp19 m.yp.le (by norm_num)
    _ ≤ _ := by
      have := m.up
      unfold x
      field_simp
      linarith [m.pow (n:=9) (by decide)]

lemma growth : s.u^(30+1)*(D s)^2 ≤ 2^(s.k) := by
  calc
    _ ≤ s.u^100*(D s)^100 := mul_le_mul (pow_le_pow_right₀ m.one (by decide))
      (pow_le_pow_right₀ m.den (by decide)) (sq_nonneg _) (pow_pos m.up _).le
    _ ≤ _ := by rw [←mul_pow,D,←mul_assoc]; exact m.ok.rich

lemma fat : s.d * ((s.A:ℝ)/2^s.k) < x s/4 := by
  rw [←mul_div_assoc]; change D s / _ < _
  unfold x; have := m.up
  field_simp
  have e : 4 < s.u := by linarith [m.big]
  calc
    _ < D s * s.u^10 * s.u := by nlinarith [mul_lt_mul_of_pos_left e (mul_pos m.dp (pow_pos this 10))]
    _ ≤ s.u^(30+1)*(D s)^2 := by
      rw [mul_assoc,←pow_succ,mul_comm]
      exact mul_le_mul (pow_le_pow_right₀ m.one (by decide)) (le_self_pow₀ m.den (by decide))
        m.dp.le (pow_pos this _).le
    _ ≤ _ := m.growth

lemma cap : s.u^30 * (s.d/2^s.k) ≤ 1/(100*D s) := by
  have := m.up
  have := m.dp
  have d : s.d ≤ D s := le_mul_of_one_le_right (by positivity) (by linarith [m.ok.A])
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ s.u^30 * D s * (s.u * D s) := by
      have : (100:ℝ) ≤ s.u := by linarith [m.big]
      gcongr
    _ = s.u^(30+1)*(D s)^2 := by ring
    _ ≤ _ := by rw [one_mul]; exact m.growth

open Real in
lemma radius_le : radius s.d s.A (x s) ≤ 70000*s.u := by
  have d := zero_lt_one.trans_le m.d
  have a := zero_lt_two.trans_le m.ok.A
  have := m.up
  have a' : log s.A ≥ 0 := log_nonneg (by linarith [m.ok.A])
  have l := m.ok.modest
  rw [log_mul d.ne' a.ne'] at l
  unfold radius x
  rw [log_div, log_div (by norm_num : (1:ℝ) ≠ 0), log_one, log_pow, log_mul, log_mul, log_pow]
  · push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 65536 by norm_num),log_le_sub_one_of_pos m.up,m.one]
  all_goals positivity

lemma y1 : m.y ≤ 1 := m.yp19.trans
  ((div_le_one (pow_pos m.up _)).mpr (one_le_pow₀ m.one))

lemma hank : hankFee m.l m.y (x s) (radius s.d s.A (x s)) 3 ≤ s.u^2 := by
  have pack (r : ℝ) (l : r ≤ 70000*s.u) : spoolFee m.l m.y (x s) r ≤ 10^8*s.u := by
    have u := m.up
    have z := add_le_add m.high'.2.2.2.2.2.2 l
    unfold spoolFee
    linarith only [u, mul_le_mul z m.y1 m.yp.le (by positivity),
      mul_le_mul l m.x1 m.xp.le (by positivity)]
  have ep : Real.exp 3 ≤ 27 := by
    rw [show (3:ℝ)=↑(3:ℕ) * 1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans (by norm_num)
  have k := pack _ m.radius_le
  rw [hankFee]
  calc
    _ ≤ 10^8*s.u + Real.exp 3 * (14*(3+4*(10^8*s.u))) := by gcongr
    _ ≤ 10^8*s.u + 27 * (14*(3+4*(10^8*s.u))) := by have := m.up; gcongr
    _ ≤ _ := by nlinarith [m.big]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix
