module

public import OAI.NumberTheory.ABC.Effective.Rational.Case
public import OAI.NumberTheory.ABC.Effective.Rational.Replacement
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import OAI.NumberTheory.ABC.Effective.Bounds

namespace OAI.NumberTheory.ABC.Effective.Rational.Case

open Real ABC.Rational Probes

variable (C : Case)

private lemma power {j : ℕ} (hj : j ≤ 10000) : (C.k : ℝ) ^ j ≤ C.X :=
  (pow_le_pow_right₀ C.one_le_k hj).trans C.k_pow_le

private lemma X_big : 101 ≤ C.X :=
  ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans
    (C.s_le_k.trans C.k_le_X)

public lemma digit_square_le_degree : C.k ^ 2 ≤ C.T := by
  have h : C.X ≤ C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide : 3 ≠ 0))).trans C.q_lo).trans C.T_lo
  exact_mod_cast (C.power (by decide : 2 ≤ 10000)).trans h

public lemma length_bound_le_degree : C.s ^ 6 + 2 ≤ C.T := by
  refine le_trans ?_ C.digit_square_le_degree
  have h : C.s ^ 6 ≤ C.k := by
    exact_mod_cast (pow_le_pow_right₀ C.one_le_s (by decide : 6 ≤ 300)).trans C.s_pow
  have k2 : 2 ≤ C.k := by
    exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans C.s_le_k
  exact (add_le_add h k2).trans (by rw [← two_mul, sq]; exact Nat.mul_le_mul_right _ k2)

/-- For the counts of rows and columns. -/
public lemma log_dimension_bound {n : ℕ} (hn : 0 < n)
    (h : n ≤ C.T ^ (C.k ^ 5)) : log n ≤ C.X ^ 5 := by
  have est : log C.T ≤ C.X ^ 2 := by
    refine (log_le_log C.T_pos C.T_hi).trans ?_
    rw [log_pow, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg (by linarith only [C.X_big]) C.log_H (by norm_num) C.X_pos.le
  refine (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_X (by decide : 3 ≤ 5))
  rw [pow_succ' C.X 2]
  exact mul_le_mul_of_nonneg (C.power (by decide)) est (by positivity) (sq_nonneg _)

/-! ### Labels and cheap replacements -/

private lemma modulus_bound (ℓ : C.primes) :
    ((ℓ.val ^ C.s : ℕ) : ℝ) ≤ exp (C.X ^ 4 - 1) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (C.prime_hi ℓ) _).trans ?_
  apply (log_le_iff_le_exp (pow_pos (pow_pos C.H_pos _) _)).mp
  rw [log_pow, log_pow, Nat.cast_ofNat]
  have step := mul_le_mul_of_nonneg
    ((by norm_num : (100 : ℝ) ≤ 101).trans C.X_big) C.log_H (by norm_num) C.X_pos.le
  have x2 : 2 ≤ C.X := by linarith only [C.X_big]
  calc
    _ ≤ C.X * (C.X * C.X) :=
      mul_le_mul_of_nonneg (C.s_le_k.trans C.k_le_X) step (Nat.cast_nonneg _)
        (mul_nonneg C.X_pos.le C.X_pos.le)
    _ ≤ _ := by
      rw [pow_succ C.X 3]
      linarith only [one_le_pow₀ (n := 3) C.one_le_X,
        mul_le_mul_of_nonneg_left x2 (pow_nonneg C.X_pos.le 3)]

/-- Build labels indexed as in the criterion; none indexes the target. -/
public lemma labels (r : Record C.param C.t) :
    ∃ z : C.Label → C.param.Axis → ℤ, z none = r.z ∧
      (∀ i, IsLabel (digitForm r.c) (z i)) ∧
      (∀ ℓ : C.primes, ∀ j, (z (some ℓ) j : ZMod (ℓ.val ^ C.s)) = z none j) ∧
      ∀ ℓ : C.primes, ∀ j, |(z (some ℓ) j : ℝ)| ≤ exp (C.X ^ 5) := by
  have hm (ℓ : C.primes) : 1 < ℓ.val ^ C.s :=
    one_lt_pow₀ (C.prime ℓ).one_lt (NeZero.ne _)
  choose y label cong cost using fun ℓ : C.primes =>
    replace_label r (hm ℓ) (one_le_pow₀ C.one_le_X) (C.modulus_bound ℓ)
  refine ⟨fun i => i.elim r.z y, rfl, ?_, cong, ?_⟩
  · rintro (_ | ℓ)
    · exact target_label r
    · exact label ℓ
  · intro ℓ j
    refine (cost ℓ j).trans (exp_le_exp.mpr ?_)
    rw [pow_succ' C.X 4]
    exact mul_le_mul_of_nonneg_right (C.power (by decide)) (pow_nonneg C.X_pos.le _)

/-- The probe estimate needed for a cheap label. -/
public lemma cheap_probe (c : C.param.Code) (y : C.param.Axis → ℤ)
    (hy : ∀ j, |(y j : ℝ)| ≤ exp (C.X ^ 5))
    (i : Fin 3) (r j) :
    |((digitForm c).S C.ε C.T (C.param.J C.T) y i r j : ℝ)| ≤
      exp (3 * (C.T * C.X ^ 995)) := by
  have hx : 0 ≤ C.X ^ 5 := pow_nonneg C.X_pos.le _
  refine (abs_S_le (digitForm c) C.εpos.le (NeZero.pos _) hx
    (fun b => (hy b).trans (le_add_of_nonneg_right zero_le_one)) i
    (norm_g c i) r j).trans (exp_le_exp.mpr ?_)
  have tiny : 3 ≤ C.X ^ 5 :=
    (by linarith only [C.X_big] : 3 ≤ C.X).trans (le_self_pow₀ C.one_le_X (by decide))
  have hμ : (digitForm c).mu C.ε i + 2 ≤ C.X := by
    have hu : (digitForm c).K + (3 : ℝ) ≤ C.X := by
      refine le_trans ?_ (C.power (by decide : 2 ≤ 10000))
      exact_mod_cast K_rough c
    exact (add_le_add (mu_le (digitForm c) (eps_le_half C.param) i)
      (by norm_num : (2 : ℝ) ≤ 3)).trans hu
  rw [mul_comm (C.T : ℝ), ← mul_assoc 3]
  apply mul_le_mul_of_nonneg_right _ C.T_pos.le
  calc
    _ ≤ (3 * C.X ^ 5) * C.X :=
      mul_le_mul_of_nonneg (by linarith only [tiny]) hμ (by positivity) C.X_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ C.one_le_X (by decide))
        (by norm_num)

end OAI.NumberTheory.ABC.Effective.Rational.Case
