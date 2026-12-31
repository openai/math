module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal.Identities
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Block bounds

The normalized Pascal block across pole places, and its
compression at a place with short increments. Costs exponential,
unoptimized.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal

open Matrix Finset Real

variable {F : Type*} [Field F] {k m n L : ℕ} {v : AbsoluteValue F ℝ} {c a b : ℝ}

def Fee (v : AbsoluteValue F ℝ) (A : Matrix (Fin k) (Fin m) F) (b : ℝ) :=
  ∀ i j, v (A i j) ≤ exp b

variable {A : Matrix (Fin k) (Fin m) F}

lemma Fee.mono (h : Fee v A a) (hab : a ≤ b) : Fee v A b :=
  fun i j => (h i j).trans (exp_le_exp.mpr hab)

def Tax (v : AbsoluteValue F ℝ) (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsNonarchimedean v)

lemma Tax.nn (h : Tax v c) : 0 ≤ c := by rcases h with rfl|⟨rfl,_⟩ <;> norm_num

lemma Tax.touch (h : Tax v c) (r t : ℕ) : v (r.choose t) ≤ exp (r*c) := by
  rcases h with rfl|⟨rfl,h⟩
  · have cast (n : ℕ) : v n ≤ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,Nat.cast_succ]
        exact (v.add_le ..).trans (add_le_add ih (map_one v).le)
    refine (cast _).trans (le_trans (b := (2:ℝ)^r) ?_ ?_)
    · exact_mod_cast Nat.choose_le_two_pow r t
    · rw [exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  · rw [mul_zero,exp_zero]; exact h.apply_natCast_le_one (by simp) (by simp)

private lemma cash {x y : F} (hx : v x ≤ exp a) (hy : v y ≤ exp b) :
    v (x*y) ≤ exp (a+b) := by
  rw [map_mul,exp_add]
  exact mul_le_mul hx hy (v.nonneg _) (exp_pos _).le

lemma Fee.mul (tax : Tax v c) {B : Matrix (Fin m) (Fin n) F}
    (h : Fee v A a) (g : Fee v B b) :
    Fee v (A*B) (m*c + (a+b)) := by
  intro i j
  have term t := cash (h i t) (g t j)
  rw [Matrix.mul_apply]
  rcases tax with rfl|⟨rfl,na⟩
  · refine (v.sum_le ..).trans ((sum_le_card_nsmul _ _ _ (fun t _ => term t)).trans ?_)
    rw [nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,exp_add (m : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp m]) (exp_pos _).le
  · rw [mul_zero,zero_add]
    rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with e|e
    · rw [e,sum_empty,map_zero]; exact (exp_pos _).le
    · exact (na.apply_sum_le_sup e).trans (sup'_le _ _ fun t _ => term t)

private lemma power {x : F} (hx : v x ≤ exp a) (j : ℕ) :
    v (x^j) ≤ exp (j*a) := by
  rw [exp_nat_mul,map_pow]
  exact pow_le_pow_left₀ (v.nonneg _) hx j

namespace Tax

variable (tax : Tax v c) {x : F}
include tax

lemma rotate (hx : v x ≤ exp a) (ha : 0 ≤ a) :
    Fee v (shift L k m x) (((L:ℝ) + m)*c + m*a) := by
  intro t r
  rw [shift,of_apply]
  apply (cash (tax.touch _ _) (power hx _)).trans
  apply exp_le_exp.mpr
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ tax.nn) (mul_le_mul_of_nonneg_right ?_ ha)
  · exact_mod_cast Nat.add_le_add_left r.isLt.le L
  · exact_mod_cast (show r.val - t.val ≤ m by omega)

lemma inverse : Fee v (left L k) (((L:ℝ) + 3*k)*c) := by
  have neg : v (-1) ≤ exp 0 := by rw [v.map_neg,map_one,exp_zero]
  have tr : Fee v (shift L k k (-1))ᵀ (((L:ℝ) + k)*c + k*0) :=
    fun _ _ => tax.rotate neg le_rfl _ _
  exact (Fee.mul tax (tax.rotate neg le_rfl) tr).mono (by push_cast; exact le_of_eq (by ring))

lemma page (hx : v (1+x)⁻¹ ≤ exp a) (hab : a ≤ b) (hb : 0 ≤ b) :
    Fee v (sheet L k m x)
      (((L:ℝ)+m+k)*c + ((L+1:ℝ)*a + ((m:ℝ)+k)*b)) := by
  intro t r
  rw [sheet,of_apply,div_eq_mul_inv,←inv_pow]
  apply (cash (tax.touch _ _) (power hx _)).trans
  apply exp_le_exp.mpr
  push_cast
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ tax.nn) ?_
  · gcongr <;> omega
  rw [show (L:ℝ) + r.val + t.val + 1 = (L+1:ℝ) + (r.val+t.val:ℝ) by ring, add_mul]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by gcongr <;> omega) hb)

lemma charge (hx : v (1+x)⁻¹ ≤ exp a) (hab : a ≤ b) (hb : 0 ≤ b) :
    Fee v (block L k x)
      ((2*(L:ℝ)+6*k)*c + (L+1:ℝ)*a + 2*(k:ℝ)*b) :=
  (Fee.mul tax tax.inverse (tax.page hx hab hb)).mono (by exact le_of_eq (by ring))

lemma low_bound (hx : v x ≤ exp a) (ha : 0 ≤ a) :
    Fee v (low L k m x) (((L:ℝ)+k+3*m)*c + m*a) := by
  have h : v (-x) ≤ exp a := by rwa [v.map_neg]
  have e : v (1+0)⁻¹ ≤ exp 0 := by simp
  exact (Fee.mul tax (tax.rotate h ha) (tax.page e le_rfl le_rfl)).mono
    (by push_cast; exact le_of_eq (by ring))

lemma high_bound (hx : v x ≤ exp a) (ha : 0 ≤ a) :
    Fee v (high L k m x) (((L:ℝ)+4*k+m)*c + m*a) := by
  have h : v (-x) ≤ exp a := by rwa [v.map_neg]
  exact (Fee.mul tax tax.inverse (tax.rotate h ha)).mono (by push_cast; exact le_of_eq (by ring))

end Tax

private lemma tail_succ (p n : ℕ) (x : F) :
    series (p+1) (n+1) x = series p (n+1) x + series (p+1) n x * (-x) := by
  unfold series
  rw [sum_range_succ',sum_range_succ' _ n]
  simp only [Nat.choose_zero_right,pow_zero,Nat.cast_one,mul_one,add_zero]
  rw [add_right_comm _ 1 (_ * _),sum_mul,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show p+1+(i+1) = p+(i+1)+1 by omega, Nat.choose_succ_succ,
    show p+1+i = p+(i+1) by omega, Nat.cast_add,pow_succ]
  ring

private lemma tail_zero (n : ℕ) (x : F) :
    series 0 (n+1) x = 1 + series 0 n x * (-x) := by
  unfold series
  rw [sum_range_succ',sum_mul]
  simp [pow_succ,add_comm]

private lemma tail {x : F} (na : IsNonarchimedean v) (hx : v x < 1) (p n : ℕ) :
    v (((1+x)^(p+1))⁻¹ - series p n x) ≤ (v x)^n := by
  have unit : v (1+x) = 1 := by rw [na.add_eq_left_of_lt (by simp) (by rwa [map_one]),map_one]
  have nz : 1+x ≠ 0 := by intro e; rw [e,map_zero] at unit; exact zero_ne_one unit
  induction n generalizing p with
  | zero => simp [series,unit]
  | succ n ih =>
    have step (p) : v ((((1+x)^(p+1))⁻¹ - series p n x) * (-x)) ≤ (v x)^(n+1) := by
      rw [map_mul,v.map_neg,pow_succ _ n]
      exact mul_le_mul_of_nonneg_right (ih p) (v.nonneg _)
    induction p with
    | zero =>
      rw [tail_zero]
      convert step 0 using 2
      rw [zero_add,pow_one]
      field_simp; ring
    | succ p h =>
      rw [tail_succ]
      have b := max_le h (step (p+1))
      convert (na _ _).trans b using 2
      field_simp; ring

lemma compression (na : IsNonarchimedean v) (ha : a < 0) (x y : F) (hx : v (x+y) ≤ exp a)
    (km : k ≤ m) :
    Fee v (block L k (x+y) - high L k m y * low L k m x) (((m:ℝ)-k)*a) := by
  have small := hx.trans_lt (exp_lt_one_iff.mpr ha)
  have tax : Tax v 0 := Or.inr ⟨rfl,na⟩
  have bound : Fee v (err L k m (x+y)) (((m:ℝ)-k)*a) := by
    intro t r
    rw [err_eq km,map_mul]
    apply (mul_le_mul (na.apply_natCast_le_one (by simp) (by simp)) (tail na small _ _) (v.nonneg _) zero_le_one).trans
    rw [one_mul]
    apply (pow_le_pow_left₀ (v.nonneg _) hx _).trans
    rw [← exp_nat_mul]
    rw [exp_le_exp,Nat.cast_sub (by omega)]
    exact mul_le_mul_of_nonpos_right (by gcongr; omega) ha.le
  rw [difference]
  exact (Fee.mul tax tax.inverse bound).mono (by simp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal
