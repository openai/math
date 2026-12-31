module

public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The nilpotent exponential is a bijection
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.LieTheory.Langlands.IsNilpotent
open _root_.IsNilpotent
open Langlands

variable {A : Type*} [Ring A] [Module ℚ A]

theorem commute_exp_right {x y : A} (h : Commute x y) : Commute x (exp y) :=
  Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _

private theorem exp_tail {x : A} (hx : IsNilpotent x) :
    ∃ z, Commute x z ∧ exp x = z * x ^ 2 + x + 1 := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨∑ i ∈ Finset.range n, ((i + 2).factorial : ℚ)⁻¹ • x ^ i, ?_, ?_⟩
  · exact Commute.sum_right _ _ _ fun _ _ => ((Commute.refl x).pow_right _).smul_right _
  · rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right n 2) hn),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_mul]
    simp only [Nat.factorial_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
      one_smul, pow_one, smul_mul_assoc, ← pow_add]

theorem exp_sub_one_factor {x : A} (hx : IsNilpotent x) :
    ∃ u, IsUnit u ∧ exp x - 1 = u * x := by
  obtain ⟨z, h, e⟩ := exp_tail hx
  refine ⟨1 + z * x, (h.symm.isNilpotent_mul_left hx).isUnit_one_add, ?_⟩
  rw [e, add_sub_cancel_right, add_comm, add_mul, one_mul, mul_assoc, sq]

theorem exp_eq_one_iff {x : A} (hx : IsNilpotent x) : exp x = 1 ↔ x = 0 := by
  obtain ⟨u, h, e⟩ := hx.exp_sub_one_factor
  rw [← sub_eq_zero, e, h.mul_right_eq_zero]

-- Solve for a logarithm recursively, correcting an error of smaller nilpotency order.
private theorem exists_log_aux {x : A} {n : ℕ} (hx : x ^ (n + 1) = 0) :
    ∃ z, IsNilpotent z ∧ exp z = x + 1 ∧ ∀ a, Commute a x → Commute a z := by
  induction n generalizing x with
  | zero =>
    rw [pow_one] at hx
    subst x
    exact ⟨0, ⟨1, pow_one _⟩, by rw [exp_zero, zero_add], fun _ h => h⟩
  | succ n ih =>
    have hnx : IsNilpotent x := ⟨_, hx⟩
    let y := exp (-x) * (x + 1 - exp x)
    have hy : y ^ (n + 1) = 0 := by
      obtain ⟨t, ht, e⟩ := exp_tail hnx
      have hy' : y = (exp (-x) * -t) * x ^ 2 := by
        unfold y
        rw [e, add_sub_add_right_eq_sub, sub_add_eq_sub_sub_swap, sub_self, zero_sub,
          mul_assoc, neg_mul]
      have hc : Commute (exp (-x) * -t) (x ^ 2) :=
        (((commute_exp_right (Commute.refl x).neg_right).mul_right ht.neg_right).symm).pow_right _
      rw [hy', hc.mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) hx, mul_zero]
    obtain ⟨z, hz, ez, cz⟩ := ih hy
    have cz' (a) (h : Commute a x) : Commute a z :=
      cz _ ((commute_exp_right h.neg_right).mul_right
        ((h.add_right (Commute.one_right _)).sub_right (commute_exp_right h)))
    have c := cz' _ (Commute.refl x)
    refine ⟨x + z, c.isNilpotent_add hnx hz, ?_, fun _ h => h.add_right (cz' _ h)⟩
    rw [exp_add_of_commute c hnx hz, ez, mul_add, mul_one]
    unfold y
    rw [← mul_assoc, hnx.exp_mul_exp_neg_self, one_mul, sub_add_cancel]

private theorem exists_log_comm {x : A} (hx : IsNilpotent (x - 1)) :
    ∃ z, IsNilpotent z ∧ exp z = x ∧ ∀ a, Commute a x → Commute a z := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨z, hz, ez, cz⟩ := exists_log_aux (pow_eq_zero_of_le n.le_succ hn)
  rw [sub_add_cancel] at ez
  exact ⟨z, hz, ez, fun _ h => cz _ (h.sub_right (Commute.one_right _))⟩

theorem exists_log {x : A} (hx : IsNilpotent (x - 1)) :
    ∃ z, IsNilpotent z ∧ exp z = x := by
  obtain ⟨z, hz, ez, -⟩ := exists_log_comm hx
  exact ⟨z, hz, ez⟩

theorem exp_inj {x y : A} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (e : exp x = exp y) : x = y := by
  obtain ⟨z, hz, ez, cz⟩ := exists_log_comm hx.isNilpotent_exp_sub_one
  have key (t : A) (ht : IsNilpotent t) (et : exp t = exp x) : t = z := by
    have c : Commute t (-z) :=
      (cz _ (et ▸ commute_exp_right (Commute.refl t))).neg_right
    rw [← sub_eq_zero, sub_eq_add_neg, ← (c.isNilpotent_add ht hz.neg).exp_eq_one_iff,
      exp_add_of_commute c ht hz.neg, et, ← ez, hz.exp_mul_exp_neg_self]
  exact (key x hx rfl).trans (key y hy e.symm).symm

theorem deriv_exp (d : A →+ A) (hd : ∀ x y, d (x * y) = d x * y + x * d y)
    {x : A} (hx : IsNilpotent x) (hc : Commute (d x) x) :
    d (exp x) = exp x * d x := by
  have h1 : d 1 = 0 := by simpa using (hd 1 1).symm
  have hp (i : ℕ) : d (x ^ (i + 1)) = ((i : ℚ) + 1) • (x ^ i * d x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [_root_.pow_succ, hd, ih, smul_mul_assoc, mul_assoc, hc.eq, ← mul_assoc, ← _root_.pow_succ,
        Nat.cast_succ]
      conv_rhs => rw [add_smul, one_smul]
  obtain ⟨n, hn⟩ := hx
  conv_rhs => rw [exp_eq_sum hn, Finset.sum_mul]
  rw [exp_eq_sum (pow_eq_zero_of_le n.le_succ hn), Finset.sum_range_succ', pow_zero, map_add,
    map_rat_smul, h1, smul_zero, add_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, hp, smul_mul_assoc, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_rev, inv_mul_cancel_right₀ (by positivity)]

end OAI.LieTheory.Langlands.IsNilpotent
