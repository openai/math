module
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

/-!
# Staircase interpolation

From monomials we produce taps `(a,i)`, for a letter and an order,
valued on a packet jet `z + X`. The pairing with orders on the row
side is triangular; coefficients below order i vanish, while the
order-i coefficient selects the packet letter (one for a match,
zero otherwise).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

structure Keypad (D K : Type*) [NormedField K] where
  key : D → K
  bound : ∀ a, ‖key a‖ ≤ 1
  sep : ∀ ⦃a b⦄, a ≠ b → ‖key a - key b‖ = 1

namespace Keypad
open Polynomial
open scoped Classical

variable {D K : Type*} [NormedField K] (k : Keypad D K)

def step (a b : D) : K[X] :=
  C ((k.key a - k.key b)⁻¹) * (X - C (k.key b))

variable [Fintype D]

def pick (a : D) : K[X] := ∏ b ∈ Finset.univ.erase a, k.step a b

def stair (a : D) (i : ℕ) : K[X] :=
  (k.pick a)^(i+1) * (X - C (k.key a))^i


theorem deg (a : D) (i : ℕ) :
    (k.stair a i).natDegree < Fintype.card D * (i+1) := by
  have p : (k.pick a).natDegree + 1 ≤ Fintype.card D := by
    have e : (k.pick a).natDegree ≤ (Finset.univ.erase a).card := by
      apply (natDegree_prod_le ..).trans
      exact (Finset.sum_le_card_nsmul _ _ 1 (fun b _ =>
        (natDegree_C_mul_le ..).trans_eq (natDegree_X_sub_C _))).trans (by simp)
    exact (Nat.add_le_add_right e 1).trans_eq
      (Finset.card_erase_add_one (Finset.mem_univ a))
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow, natDegree_pow, natDegree_X_sub_C]
  calc
    (i+1) * _ + i * 1 < (i+1) * ((k.pick a).natDegree + 1) := by
      rw [mul_add]; omega
    _ ≤ _ := (Nat.mul_le_mul_left _ p).trans_eq (mul_comm ..)


section Norm
variable [IsUltrametricDist K]

private def integral (K : Type*) [NormedField K] [IsUltrametricDist K] : Submonoid K[X] where
  carrier := {f | ∀ n, ‖f.coeff n‖ ≤ 1}
  one_mem' := by
    intro n
    rw [coeff_one]
    split <;> simp
  mul_mem' := by
    intro f g h k n
    rw [coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro p _
    exact norm_mul_le_of_le (h _) (k _) |>.trans (by simp)

private theorem integral_C {x : K} (h : ‖x‖ ≤ 1) : C x ∈ integral K := by
  intro n
  rw [coeff_C]
  split
  · exact h
  · simp

omit [Fintype D] in
private theorem integral_poly (a : D) : X - C (k.key a) ∈ integral K := by
  intro n
  rcases n with _ | _ | n
  · simpa using k.bound a
  · simp
  · simp [coeff_X]

theorem norm_coeff (a : D) (i n : ℕ) :
    ‖(k.stair a i).coeff n‖ ≤ 1 := by
  have t : k.stair a i ∈ integral K := by
    refine mul_mem (pow_mem ?_ _) (pow_mem (k.integral_poly _) _)
    apply prod_mem
    intro b hb
    refine mul_mem (integral_C ?_) (k.integral_poly _)
    rw [norm_inv, k.sep (Finset.mem_erase.mp hb).1.symm, inv_one]
  exact t n

end Norm


theorem eval_pick (a d : D) :
    (k.pick a).eval (k.key d) = if a = d then 1 else 0 := by
  rw [pick, eval_prod]
  split_ifs with h
  · subst d
    apply Finset.prod_eq_one
    intro b hb
    simp only [step, eval_mul, eval_C, eval_sub, eval_X]
    apply inv_mul_cancel₀
    exact norm_ne_zero_iff.mp (by rw [k.sep (Finset.mem_erase.mp hb).1.symm]; simp)
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ d⟩)
    simp [step]

def read (a : D) (i : ℕ) (d : D) (j : ℕ) : K :=
  ((k.stair a i).comp (C (k.key d) + X)).coeff j

theorem read_le (a d : D) {i j} (h : j ≤ i) :
    k.read a i d j = if a = d ∧ j = i then 1 else 0 := by
  rw [read, stair, mul_comp, pow_comp, pow_comp]
  by_cases hd : a = d
  · subst d
    rw [sub_comp, X_comp, C_comp, add_sub_cancel_left]
    rcases h.eq_or_lt with rfl | lt
    · have sh (f : K[X]) : (f * X^j).coeff j = f.coeff 0 := by simpa using coeff_mul_X_pow f j 0
      rw [sh, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
      simp [eval_pick]
    · rw [_root_.ite_eq_right (by simpa using lt.ne)]
      exact X_pow_dvd_iff.mp (dvd_mul_left (X ^ i) _) _ lt
  · rw [_root_.ite_eq_right (by simp [hd])]
    apply X_pow_dvd_iff.mp _ j (Nat.lt_succ_of_le h)
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp]
    simp [eval_pick, hd]


def moment (z : K) (i j : ℕ) : K := ((C z + X)^i).coeff j

theorem moment_zero (i j : ℕ) :
    moment (0 : K) i j = if i = j then 1 else 0 := by
  simp [moment, coeff_X_pow, eq_comm]

theorem moment_mv (z : K) (i : ℕ) (d : Unit →₀ ℕ) :
    AddMonoidAlgebra.coeff ((MvPolynomial.C z + MvPolynomial.X ())^i) d
      = moment z i (d ()) := by
  have hd : Finsupp.single default (d ()) = d := by
    ext
    exact Finsupp.single_eq_same
  let P := ((MvPolynomial.C z + MvPolynomial.X ())^i)
  have t := MvPolynomial.coeff_uniqueAlgEquiv K P (d ())
  rw [hd] at t
  rw [← t]
  simp [moment, MvPolynomial.uniqueAlgEquiv_apply, P]

theorem read_sum (a : D) (i : ℕ) (d : D) (j : ℕ) :
    k.read a i d j = ∑ᶠ n, moment (k.key d) n j * (k.stair a i).coeff n := by
  rw [read, comp_eq_sum_left, coeff_sum]
  simp only [coeff_C_mul, sum_def]
  rw [finsum_eq_sum_of_support_subset _ (s := (k.stair a i).support)]
  · exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
  · intro n h
    exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)


theorem coeff_bound (a : D) (i n : ℕ) (h : (k.stair a i).coeff n ≠ 0) :
    n < Fintype.card D * (i+1) :=
  (le_natDegree_of_ne_zero h).trans_lt (k.deg a i)

end Keypad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
