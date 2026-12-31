module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground

/-!
# Elementary rational height

We use explicit coordinates throughout, so work directly with
numerators and denominators.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Real

def ht (q : ℚ) := log (max |(q.num : ℝ)| (q.den : ℝ))

namespace ht

theorem exp_eq (q : ℚ) : exp (ht q) = max |(q.num : ℝ)| (q.den : ℝ) := by
  have := q.den_pos
  exact exp_log (by positivity)

theorem num (q : ℚ) : |(q.num : ℝ)| ≤ exp (ht q) := by
  rw [exp_eq]; exact le_max_left ..

theorem den (q : ℚ) : (q.den : ℝ) ≤ exp (ht q) := by
  rw [exp_eq]; exact le_max_right ..

theorem nonneg (q : ℚ) : 0 ≤ ht q := by
  apply one_le_exp_iff.mp
  apply le_trans _ (den q)
  exact_mod_cast q.den_pos

theorem le (q : ℚ) (L : ℝ) :
    ht q ≤ L ↔ |(q.num : ℝ)| ≤ exp L ∧ (q.den : ℝ) ≤ exp L := by
  rw [← exp_le_exp, exp_eq, max_le_iff]

/-- Useful also for fiber counting. -/
theorem witness (q : ℚ) (n d : ℤ) (h : (d : ℚ) * q = n) :
    ∃ c : ℤ, n = c * q.num ∧ d = c * q.den := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp only [Int.cast_zero, zero_mul] at h
    have : n = 0 := by exact_mod_cast h.symm
    exact ⟨0, by simp [this]⟩
  · rw [show q = (n : ℚ) / d by exact (eq_div_iff (by exact_mod_cast hd)).2 (mul_comm .. |>.trans h)]
    exact Rat.exists_eq_mul_div_num_and_eq_mul_div_den n hd

theorem of_fraction (q : ℚ) (n d : ℤ) {L : ℝ}
    (hd : d ≠ 0) (h : (d : ℚ) * q = n)
    (hn : |(n : ℝ)| ≤ exp L) (hd' : |(d : ℝ)| ≤ exp L) :
    ht q ≤ L := by
  obtain ⟨c,rfl,rfl⟩ := witness q n d h
  have hc : 1 ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs (left_ne_zero_of_mul hd)
  rw [le]
  push_cast at hn hd'
  rw [abs_mul] at hn
  rw [abs_mul, Nat.abs_cast] at hd'
  exact ⟨(le_mul_of_one_le_left (abs_nonneg _) hc).trans hn,
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hc).trans hd'⟩

theorem int (n : ℤ) {L : ℝ} (hL : 0 ≤ L) (h : |(n : ℝ)| ≤ exp L) : ht (n : ℚ) ≤ L :=
  of_fraction _ n 1 one_ne_zero (by simp) h (by simpa using one_le_exp_iff.mpr hL)

@[simp] theorem zero : ht 0 = 0 := by simp [ht]

@[simp] theorem neg (q : ℚ) : ht (-q) = ht q := by simp [ht]

private theorem inv_le (q : ℚ) : ht q⁻¹ ≤ ht q := by
  rcases eq_or_ne q 0 with rfl|hq
  · simp
  refine of_fraction _ q.den q.num (by simpa) ?_ (by simpa using den q) (num q)
  push_cast
  rw [← q.den_mul_eq_num, mul_inv_cancel_right₀ hq]

@[simp] theorem inv (q : ℚ) : ht q⁻¹ = ht q := (inv_le q).antisymm (by simpa using inv_le q⁻¹)

theorem mul (q r : ℚ) : ht (q * r) ≤ ht q + ht r := by
  have := q.den_pos
  have := r.den_pos
  apply of_fraction _ (q.num * r.num) (q.den * (r.den : ℤ)) (by positivity)
  · push_cast
    rw [← q.den_mul_eq_num, ← r.den_mul_eq_num]
    ring
  · rw [Int.cast_mul, abs_mul, exp_add]
    exact mul_le_mul (num q) (num r) (by positivity) (by positivity)
  · push_cast
    rw [abs_of_pos (by positivity), exp_add]
    exact mul_le_mul (den q) (den r) (by positivity) (by positivity)

theorem add (q r : ℚ) : ht (q + r) ≤ ht q + ht r + 1 := by
  have := q.den_pos
  have := r.den_pos
  apply of_fraction _ (q.num * r.den + r.num * q.den) (q.den * (r.den : ℤ)) (by positivity)
  · push_cast
    rw [← q.den_mul_eq_num, ← r.den_mul_eq_num]
    ring
  · push_cast
    rw [exp_add, exp_add]
    apply le_trans (abs_add_le _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp 1 by
      linarith [Real.add_one_le_exp 1]) (by positivity))
    rw [abs_mul, Nat.abs_cast, abs_mul, Nat.abs_cast, mul_two]
    apply add_le_add
    · exact mul_le_mul (num q) (den r) (by positivity) (by positivity)
    · rw [mul_comm]
      exact mul_le_mul (den q) (num r) (by positivity) (by positivity)

  · push_cast
    rw [abs_of_pos (by positivity)]
    apply le_trans _ (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
    rw [exp_add]
    exact mul_le_mul (den q) (den r) (by positivity) (by positivity)

/-- Every conjugate of a rational number in a ground field. -/
theorem norm_cast (K : Type) [NormedField K] [CharZero K] [Ground K] (q : ℚ) :
    ‖(q : K)‖ ≤ exp (ht q) := by
  have hq : (q.den : K) * q = q.num := by exact_mod_cast q.den_mul_eq_num
  have := q.den_pos
  apply le_of_mul_le_mul_left _ (by rw [norm_pos_iff]; exact_mod_cast this.ne' : 0 < ‖(q.den : K)‖)
  rw [← norm_mul, hq]
  apply (int_le_bump K (num q)).trans
  simpa using bump_le_int K (z := q.den) (by simpa using den q) (by positivity)

/-- Height of positive rationals n and 1/n. -/
theorem natural (n : ℕ) (hn : 0 < n) : ht n ≤ log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa using int n (log_nonneg hn') (by rw [exp_log (by positivity)]; simp)

theorem clear {ι : Type} [Fintype ι] (q : ι → ℚ) (L : ℝ)
    (h : ∀ i, ht (q i) ≤ L) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ exp (Fintype.card ι * L) ∧ ∀ i, (q i).den ∣ d := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ ↦ (q i).den_pos, ?_,
    fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  rw [exp_nat_mul, Nat.cast_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i ↦ ((q i).den : ℝ)) (g := fun _ ↦ exp L) (fun _ _ ↦ by positivity)
    (fun i _ ↦ (den _).trans (exp_le_exp.mpr (h i)))

theorem lift {q : ℚ} {d : ℕ} (h : q.den ∣ d) :
    ∃ z : ℤ, (d : ℚ) * q = z ∧ |(z : ℝ)| ≤ d * exp (ht q) := by
  obtain ⟨c,rfl⟩ := h
  refine ⟨c * q.num, ?_, ?_⟩
  · push_cast
    rw [← q.den_mul_eq_num]
    ring
  · have hq : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    push_cast
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hq) (num _) (by positivity)
      (by positivity)


theorem pow (q : ℚ) (n : ℕ) : ht (q^n) ≤ n * ht q := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (mul ..).trans (add_le_add_left ih _)

theorem zpow (q : ℚ) (n : ℤ) : ht (q^n) ≤ |(n : ℝ)| * ht q := by
  obtain n|n := n
  · simpa using pow q n
  · rw [zpow_negSucc, inv]
    rw [show Int.negSucc n = -(n.succ:ℤ) from rfl]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    exact pow ..

theorem sum {ι : Type} (q : ι → ℚ) (s : Finset ι) :
    ht (∑ i ∈ s, q i) ≤ ∑ i ∈ s, (ht (q i) + 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    apply (add ..).trans
    linarith

end ht

/-- Cyclotomic twist multiplier. -/
def factor (d : ℤ) (p : Nat.Primes) (j : ℕ) : ℚ :=
  (((p : ℕ) : ℚ) ^ j) ^ d

theorem factor_ne (d : ℤ) (p : Nat.Primes) (j : ℕ) :
    factor d p j ≠ 0 := by
  unfold factor
  have := p.prop.pos
  positivity

theorem tw_eq {K : Type} [Field K] [CharZero K] (d : ℤ) (s : Seq K) (p : Nat.Primes) (j : ℕ) :
    twisted d s p j = factor d p j * s p j := by
  simp [factor, twisted]

theorem factor_bound (d : ℤ) (p : Nat.Primes) (j : ℕ) :
    ht (factor d p j) ≤ |(d : ℝ)| * tau p j := by
  apply (ht.zpow ..).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (ht.pow ..).trans
  exact mul_le_mul_of_nonneg_left (ht.natural _ p.prop.pos) (by positivity)

end OAI.ArithmeticGeometry.Langlands.Pack
