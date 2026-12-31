module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Budgets and powers

`b.PowClosed k`: powering by the hypernatural `k` preserves the budget `b`.
Useful when `k` measures regularity (see e.g. Ultra.JetAt) and we want to ignore
losses like `2^k`, `k!` or powers of implicit constants.

This is automatic for standard `k`. For infinite `k`, the condition is substantial;
e.g. "at most polynomial in some infinite hyperreal" is not closed under such powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget

set_option autoImplicit false

@[expose] public section

def PowClosed (b : Budget) (k : Hy ℕ) : Prop :=
  ∀ ⦃x : Hy ℝ⦄, x ≲[b] 1 → x ^ k ≲[b] 1

variable {b : Budget} {x y z : Hy ℝ} {j k : Hy ℕ}

/-! ## More elementary bounds -/

namespace Bound

theorem rfl : x ≲[b] x := .refl _

theorem zero : 0 ≲[b] x := b.of_bound .zero

theorem const (c : ℝ) : c ≲[b] 1 := b.of_bound (.const _)

theorem of_le (hx : Ev (0 ≤ x)) (h : Ev (x ≤ y)) : x ≲[b] y := b.of_bound (.of_le hx h)

theorem of_abs_le (h : Ev (|x| ≤ |y|)) : x ≲[b] y := b.of_bound (.of_abs_le h)

theorem of_ev_eq (h : Ev (x = y)) : x ≲[b] y := b.of_bound (.of_ev_eq h)

theorem add (h : x ≲[b] z) (g : y ≲[b] z) : x + y ≲[b] z := by
  rcases bound_total x y with h'|h'
  · exact (b.of_bound (h'.add .rfl)).trans g
  · exact (b.of_bound (.add .rfl h')).trans h

theorem neg (h : x ≲[b] y) : -x ≲[b] y := (b.of_bound (.neg .rfl)).trans h

theorem abs (h : x ≲[b] y) : |x| ≲[b] y := (b.of_bound (.abs .rfl)).trans h

theorem sub (h : x ≲[b] z) (g : y ≲[b] z) : x - y ≲[b] z := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem max (h : x ≲[b] z) (g : y ≲[b] z) : max x y ≲[b] z := by
  rcases ev_or.mp (show Ev (x ≤ y ∨ y ≤ x) from .of_forall (le_total _ _)) with h'|h'
  · exact (of_ev_eq (h'.mono max_eq_right)).trans g
  · exact (of_ev_eq (h'.mono max_eq_left)).trans h

theorem mul_left (h : x ≲[b] 1) (g : y ≲[b] z) : x * y ≲[b] z := by
  simpa only [one_mul] using h.mul g

theorem mul_right (h : x ≲[b] z) (g : y ≲[b] 1) : x * y ≲[b] z := by
  simpa only [mul_one] using h.mul g

theorem pow (h : x ≲[b] y) (n : ℕ) : x ^ n ≲[b] y ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact .rfl
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Bound

/-! ## Hypernatural powers -/

namespace PowClosed

theorem const (n : ℕ) : b.PowClosed n := by
  intro x hx
  simpa only [one_pow] using hx.pow n

theorem of_le (h : b.PowClosed k) (hj : Ev (j ≤ k)) : b.PowClosed j := by
  intro x hx
  refine Bound.trans ?_ (h (.max .rfl hx.abs))
  apply Bound.of_abs_le
  filter_upwards [hj] with i hj
  rw [abs_pow, abs_pow, abs_of_pos (lt_max_of_lt_left one_pos)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)

theorem add (hj : b.PowClosed j) (hk : b.PowClosed k) : b.PowClosed (j + k) := by
  intro x hx
  simpa only [pow_add] using (hj hx).mul_left (hk hx)

theorem mul (hj : b.PowClosed j) (hk : b.PowClosed k) : b.PowClosed (j * k) := by
  intro x hx
  simpa only [pow_mul] using hk (hj hx)

theorem two_pow (h : b.PowClosed k) : 2 ^ k ≲[b] 1 := h (.const 2)

theorem cast (h : b.PowClosed k) : ↑k ≲[b] 1 := by
  refine Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall ?_)) h.two_pow
  exact_mod_cast (@Nat.lt_two_pow_self k).le

theorem factorial (h : b.PowClosed k) : ↑(Nat.factorial k) ≲[b] 1 := by
  refine Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall ?_)) (h h.cast)
  exact_mod_cast Nat.factorial_le_pow k

end PowClosed

theorem Bound.pow_of_closed (h : x ≲[b] y) (hk : b.PowClosed k) :
    x ^ k ≲[b] y ^ k := by
  obtain ⟨C, hc, _, h⟩ := h
  refine b.of_at (b.bound_one.mp (hk (b.bound_one.mpr hc))) ?_
  filter_upwards [h] with i h
  rw [abs_pow, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h k

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
