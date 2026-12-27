module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Split

open Finset

variable {R : Type*} [CommRing R]

/-- Summing lengths over direct sums is enough for the word statistics. -/
structure Trace (R : Type*) [CommRing R] where
  mass : R → ℝ
  nonneg (a) : 0 ≤ mass a
  zero : mass 0 = 0
  add {a b} : a * a = a → b * b = b → a * b = 0 → mass (a+b) = mass a + mass b

instance : CoeFun (Trace R) (fun _ => R → ℝ) := ⟨Trace.mass⟩

lemma Trace.sum (t : Trace R) {ι : Type*} (u : ι → R) (hu : ∀ i, u i * u i = u i)
    (hp : Pairwise fun i j => u i * u j = 0) (s : Finset ι) :
    t (∑ i ∈ s, u i) = ∑ i ∈ s, t (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [t.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    refine t.add (hu _) ?_ ?_
    · rw [sum_mul]
      refine sum_congr rfl (fun j hj => ?_)
      rw [mul_sum, sum_eq_single_of_mem j hj (fun k _ h => hp h.symm), hu]
    · rw [mul_sum]
      exact sum_eq_zero (fun j hj => hp (ne_of_mem_of_not_mem hj hi).symm)

structure Lights (R : Type*) [CommRing R] (n : ℕ) where
  p : Fin n → R
  idem (i) : p i * p i = p i

namespace Lights
variable {n : ℕ} (u : Lights R n) (t : Trace R)

def bit (i : Fin n) (b : Bool) := if b then u.p i else 1 - u.p i
def atom (w : Fin n → Bool) := ∏ i, u.bit i (w i)

lemma split : ∑ w, u.atom w = 1 := by
  rw [show ∑ w, u.atom w = ∏ i, ∑ b, u.bit i b from (Fintype.prod_sum u.bit).symm]
  simp [show (univ : Finset Bool) = {true,false} by decide, bit]

lemma mass_atoms (s : Finset (Fin n → Bool)) :
    ∑ w ∈ s, t (u.atom w) = t (∑ w ∈ s, u.atom w) := by
  refine (t.sum _ ?_ ?_ s).symm
  · intro w
    unfold atom
    rw [← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    unfold bit
    split
    · exact u.idem i
    · simp [mul_sub, sub_mul, u.idem]
  · intro w v h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ v i := by simpa [Function.ne_iff] using h
    rw [atom, atom, ← prod_mul_distrib]
    refine prod_eq_zero (mem_univ i) ?_
    revert hi
    cases w i <;> cases v i <;> simp [bit, mul_sub, sub_mul, u.idem]

lemma read (w) (i) :
    u.p i * u.atom w = if w i then u.atom w else 0 := by
  rw [atom, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
  cases w i <;> simp [bit, mul_sub, u.idem]

def d (w : Fin n → Bool) (i : Fin n) : ℝ := if w i then 1 else 0

lemma joint (i j) :
    ∑ w, t (u.atom w) * (d w i * d w j) = t (u.p i * u.p j) := by
  rw [← mul_one (u.p i * u.p j), ← u.split, mul_sum]
  simp only [mul_assoc, read, mul_ite, mul_zero, ← sum_filter]
  rw [← mass_atoms, sum_filter, sum_filter]
  apply sum_congr rfl
  intro w _
  unfold d; split <;> split <;> simp

lemma single (i) :
    ∑ w, t (u.atom w) * d w i = t (u.p i) := by
  have sq (w) : d w i * d w i = d w i := by unfold d; split <;> simp
  simpa only [u.idem, sq] using u.joint t i i

def shift (p : Fin n → ℝ) (w : Fin n → Bool) := ∑ i, (d w i - p i)

lemma drift (p) :
    ∑ w, t (u.atom w) * shift p w = ∑ i, (t (u.p i) - t 1 * p i) := by
  simp only [shift, mul_sum]
  rw [sum_comm]
  simp only [mul_sub, sum_sub_distrib, single, ← sum_mul, mass_atoms, split]

lemma variance {p : Fin n → ℝ} (hm : ∀ i, t (u.p i) = t 1 * p i)
    (hp : Pairwise fun i j => t (u.p i * u.p j) = t 1 * p i * p j) :
    ∑ w, t (u.atom w) * shift p w ^ 2 ≤ n * (t 1 / 4) := by
  simp only [shift, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (t 1 / 4) (fun j _ => ?_)).trans_eq (by simp)
  rw [sum_comm]
  have expand (T x a y b : ℝ) :
      T * ((x-a) * (y-b)) = T * (x*y) - T*x*b - T*y*a + T*(a*b) := by ring
  have cov (i) :
      ∑ w, t (u.atom w) * ((d w i - p i) * (d w j - p j)) =
      t (u.p i * u.p j) - t 1 * p i * p j := by
    simp only [expand, sum_add_distrib, sum_sub_distrib, joint, ← sum_mul, single,
      hm, mass_atoms, split]
    ring
  simp_rw [cov]
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ e => sub_eq_zero.mpr (hp e)), u.idem, hm]
  linarith only [mul_nonneg (t.nonneg 1) (sq_nonneg (p j - 1/2))]

/-- On the second trace the bias summed over the bits is still small,
by Chebyshev for the atom masses on the first trace followed by AC for
the sum projector of the exceptional words. Here n=k^4 bits. -/
lemma bias (z : Trace R) {k ε K : ℝ} (hk : 0 < k) (hn : (n : ℝ) = k^4)
    (hK : 0 ≤ K) (ac : ∀ a, z a ≤ ε * t 1 + K * t a)
    (p : Fin n → ℝ) (pl : ∀ i, 0 ≤ p i) (ph : ∀ i, p i ≤ 1)
    (hm : ∀ i, t (u.p i) = t 1 * p i)
    (hp : Pairwise fun i j => t (u.p i * u.p j) = t 1 * p i * p j) :
    |∑ i, (z (u.p i) - z 1 * p i)| ≤
      z 1 * k^3 + ε * t 1 * k^4 + K * (t 1 / 4) * k^2 := by
  let b w := k^3 < |shift p w|
  let : DecidablePred b := fun w => Real.decidableLT _ _
  let a := ∑ w with b w, u.atom w
  have rare : t a * k^2 ≤ t 1 / 4 := by
    rw [← mul_le_mul_iff_left₀ (pow_pos hk 4), mul_assoc, ← pow_add,
      show 2 + 4 = 3 * 2 from rfl, pow_mul]
    refine le_trans ?_ ((u.variance t hm hp).trans_eq (by rw [hn, mul_comm]))
    rw [show t a = _ from (u.mass_atoms t _).symm, sum_mul, sum_filter]
    apply sum_le_sum
    intro w _
    split
    · rename_i h
      rw [← sq_abs (shift p w)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt h) _) (t.nonneg _)
    · exact mul_nonneg (t.nonneg _) (sq_nonneg _)
  rw [← drift]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ z 1 * k^3 + z a * k^4 := by
      rw [← u.split, ← mass_atoms, show z a = _ from (u.mass_atoms z _).symm,
        sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro w _
      rw [abs_mul, abs_of_nonneg (z.nonneg _)]
      split
      · apply le_add_of_nonneg_of_le (mul_nonneg (z.nonneg _) (by positivity))
        refine mul_le_mul_of_nonneg_left ?_ (z.nonneg _)
        refine (abs_sum_le_sum_abs ..).trans ?_
        refine (sum_le_card_nsmul _ _ 1 (fun i _ => ?_)).trans_eq (by simp [hn])
        rw [d, abs_le]
        split <;> constructor <;> linarith only [pl i, ph i]
      · rename_i h
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (not_lt.mp h) (z.nonneg _)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (ac a) (pow_nonneg hk.le 4),
        mul_le_mul_of_nonneg_left rare (mul_nonneg hK (sq_nonneg k))]

end Lights
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Split
