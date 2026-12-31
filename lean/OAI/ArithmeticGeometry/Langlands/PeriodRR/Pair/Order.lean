module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.PairBasic

/-!
# Elementary order arguments for the local DVR
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

variable {K : Type} [Field K]

namespace Pair

/-- Exact order at infinity, on nonzero elements. -/
structure Order (P : Pair K) (x : K) (n : ℤ) : Prop where
  ne : x ≠ 0
  intPart : x * P.t ^ (-n) ∈ P.O
  invPart : x⁻¹ * P.t ^ n ∈ P.O

namespace Order

variable {P : Pair K} {x y : K} {n m : ℤ}

theorem mul (h : P.Order x n) (h' : P.Order y m) : P.Order (x*y) (n+m) where
  ne := mul_ne_zero h.ne h'.ne
  intPart := by
    rw [neg_add, zpow_add₀ P.t_ne, mul_mul_mul_comm]
    exact P.O.mul_mem h.intPart h'.intPart
  invPart := by
    rw [mul_inv, zpow_add₀ P.t_ne, mul_mul_mul_comm]
    exact P.O.mul_mem h.invPart h'.invPart

theorem inv (h : P.Order x n) : P.Order x⁻¹ (-n) where
  ne := inv_ne_zero h.ne
  intPart := by rw [neg_neg]; exact h.invPart
  invPart := by rw [inv_inv]; exact h.intPart

theorem zero (hne : x ≠ 0) (hi : x ∈ P.O) (hu : x⁻¹ ∈ P.O) :
    P.Order x 0 :=
  ⟨hne, by simpa only [neg_zero, zpow_zero, mul_one], by simpa only [zpow_zero,mul_one]⟩

theorem one (P : Pair K) : P.Order 1 0 :=
  zero one_ne_zero P.O.one_mem (by rw [inv_one]; exact P.O.one_mem)

theorem t_pow (P : Pair K) (n : ℤ) : P.Order (P.t ^ n) n :=
  ⟨zpow_ne_zero _ P.t_ne,
    by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ P.t_ne)]; exact P.O.one_mem,
    by rw [inv_mul_cancel₀ (zpow_ne_zero _ P.t_ne)]; exact P.O.one_mem⟩

theorem t (P : Pair K) : P.Order P.t 1 :=
  by simpa only [zpow_one] using t_pow P 1

theorem div (h : P.Order x n) (h' : P.Order y m) : P.Order (x/y) (n-m) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul h'.inv

theorem pow (h : P.Order x n) (k : ℕ) : P.Order (x ^ k) (n * k) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero]; exact .one P
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul h

theorem zpow (h : P.Order x n) (m : ℤ) : P.Order (x ^ m) (n * m) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, mul_zero]; exact .one P
  | succ k ih =>
    rw [zpow_add₀ h.ne, zpow_one, mul_add, mul_one]
    exact ih.mul h
  | pred k ih =>
    rw [zpow_sub₀ h.ne, zpow_one, mul_sub, mul_one]
    exact ih.div h

theorem int (h : P.Order x n) (hn : 0 ≤ n) : x ∈ P.O := by
  have ht : P.t ^ n ∈ P.O := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast]
    exact P.O.pow_mem P.t_mem _
  have := P.O.mul_mem h.intPart ht
  rwa [zpow_neg, inv_mul_cancel_right₀ (zpow_ne_zero _ P.t_ne)] at this

theorem pos (h : P.Order x n) (hn : 0 < n) : P.HasRes x 0 := by
  have hi := (h.div (.t P)).int (by omega)
  have := res_self.mpr hi
  rwa [mul_div_cancel₀ _ P.t_ne] at this

theorem nonneg (h : P.Order x n) (hi : x ∈ P.O) : 0 ≤ n := by
  by_contra! hn
  exact h.inv.ne (vanish (h.inv.pos (by omega)) (by rwa [inv_inv]))

theorem unique (h : P.Order x n) (h' : P.Order x m) : n = m := by
  have a := h.div h'
  have b := h'.div h
  rw [div_self h.ne] at a b
  have := b.nonneg P.O.one_mem
  have := a.nonneg P.O.one_mem
  omega

theorem nonpos (h : P.Order x n) (ha : x ∈ P.A) : n ≤ 0 := by
  by_contra! hn
  exact h.ne (vanish (h.pos hn) (P.constants ha (h.int hn.le)).2)

end Order

variable {P : Pair K}

theorem exists_order_of_pole {x : K} (hp : x ∉ P.O) : ∃ n, P.Order x n := by
  obtain ⟨k, hk⟩ := P.clear x
  induction k with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact (hp hk).elim
  | succ k ih =>
    obtain ⟨a, ha⟩ := hasRes hk
    by_cases he : a = 0
    · exact ih (res_pow.mp (he ▸ ha))
    have hu := Order.zero (ha.ne he) hk (ha.inv_mem he)
    have := hu.div ((Order.t P).pow (k+1))
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ P.t_ne)] at this
    exact ⟨_, this⟩

theorem exists_order (P : Pair K) {x : K} (hx : x ≠ 0) : ∃ n, P.Order x n := by
  by_cases hi : x ∈ P.O
  · by_cases hu : x⁻¹ ∈ P.O
    · exact ⟨_, .zero hx hi hu⟩
    obtain ⟨m, hm⟩ := exists_order_of_pole hu
    exact ⟨-m, by simpa only [inv_inv] using hm.inv⟩
  exact exists_order_of_pole hi

end Pair
end OAI.ArithmeticGeometry.Langlands.PeriodRR
