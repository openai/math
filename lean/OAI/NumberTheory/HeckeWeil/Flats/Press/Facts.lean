module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Net

/-! Basic fabric identities. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {D B X : Type}

/-- Permutation of positions following a signed direction. -/
def Frame.Good.perm [AddCommGroup X] {g : Frame D B X} (h : g.Good) (p : Port D) :
    Equiv.Perm (B × X) where
  toFun := g.send p
  invFun := g.send (rev p)
  left_inv := h p
  right_inv z := by simpa only [rev_rev] using h (rev p) z

lemma sum_port [Fintype D] {M : Type} [AddCommMonoid M] (f : Port D → M) :
    ∑ p, f p = ∑ d, f (d, false) + ∑ d, f (d, true) := by
  rw [Fintype.sum_prod_type]
  simp [sum_add_distrib, add_comm]

namespace Fabric

variable (f : Fabric D B X)

lemma load_one [Fintype D] (z p) : f.w z p ≤ f.load z :=
  single_le_sum (f := f.w z) (fun _ _ => Nat.zero_le _) (mem_univ p)

variable [Fintype D] [Fintype X]

lemma total_load (b) : ∑ p, f.total b p = ∑ x, f.load (b, x) := sum_comm

lemma rate_eq (b p) : f.rate b p =
    ((∑ x, f.vol (b, x) p : ℕ) : ℝ) / Fintype.card X := by
  cases p with
  | some => rfl
  | none => simp only [rate, vol, mean, ← total_load, Nat.cast_sum, div_eq_mul_inv, sum_mul]

variable [Fintype B]

lemma Good.sum_load [AddCommGroup X] {f : Fabric D B X} (h : f.Good) :
    ∑ z, f.load z = 2 * f.W := by
  simp_rw [load, sum_port, sum_add_distrib, W, two_mul]
  congr 1
  rw [sum_comm, sum_comm (f := fun z d => f.w z (d, false))]
  exact sum_congr rfl fun d _ => Fintype.sum_equiv (h.1.perm (d, true)) _ _ (fun z => h.2 z _)

lemma potential_ge (w) : (f.W : ℝ) ≤ f.potential w :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) w.a_ge).trans
    (le_add_of_nonneg_right (mul_nonneg w.b_nn (Real.sqrt_nonneg _)))

lemma n_le : f.n ≤ Fintype.card (B × X) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

/-- Useful global scale encoding bound. -/
lemma level_le (c : ℕ) (h : ∀ z, f.load z ≤ c) : f.level ≤ c + 1 := by
  have : (∑ b, ∑ p, f.total b p) ≤ f.n * c := calc
    _ ≤ ∑ b : B, if f.live b then Fintype.card X * c else 0 := by
      refine sum_le_sum fun b _ => ?_
      split
      · rw [total_load]
        simpa using sum_le_sum (s := univ) fun x _ => h (b, x)
      next hb => exact Nat.le_of_not_gt hb
    _ = _ := by rw [← sum_filter, sum_const]; simp [n, mul_assoc]
  exact Nat.succ_le_succ ((Nat.div_le_div_right this).trans (by
    rcases Nat.eq_zero_or_pos f.n with z | z
    · simp [z]
    · rw [Nat.mul_div_cancel_left _ z]))

end OAI.NumberTheory.HeckeWeil.Flats.Press.Fabric
