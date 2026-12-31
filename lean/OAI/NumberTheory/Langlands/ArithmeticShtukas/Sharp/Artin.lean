module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Artin's triangular reduction for commuting elements

Filtered version: carrying an ideal J of previously peeled elements, the next root x
satisfies a monic equation of degree m whose lower coefficients (i down from the top) lie in
the corresponding powers of J. This reduces high powers of x in favor of earlier
variables (and grows the ideal-power budget just by m−1).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

namespace Artin

open Polynomial

variable {R : Type*} [CommRing R]

def Budget (J : Ideal R) (d : ℕ) : Prop := J ^ (d+1) ≤ ⊥

private lemma mul_sup_pow (J I : Ideal R) (n : ℕ) :
    (J ⊔ I) ^ (n+1) ≤ (J ⊔ I) ^ n * J ⊔ I ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Ideal.mul_sup]
    refine sup_le le_sup_left ((Ideal.mul_mono ih le_rfl).trans ?_)
    rw [Ideal.sup_mul, mul_right_comm _ J]
    exact sup_le_sup (Ideal.mul_mono ((Ideal.mul_mono le_rfl le_sup_right).trans
      (pow_succ _ n).ge) le_rfl) (pow_succ I (n+1)).ge

private lemma squeeze {J : Ideal R} {d : ℕ} (hd : Budget J d) (I : Ideal R) (n : ℕ)
    (h : I ^ (n+1) ≤ (J ⊔ I)^n * J) :
    Budget (J ⊔ I) (d + n) := by
  have aux (k : ℕ) : (J ⊔ I) ^ (n+k) ≤ (J ⊔ I)^n * J^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      refine (Ideal.mul_mono ih le_rfl).trans ?_
      rw [mul_right_comm, ← pow_succ, pow_succ' J, ← mul_assoc]
      exact Ideal.mul_mono ((mul_sup_pow J I n).trans (sup_le le_rfl h)) le_rfl
  rw [Budget, Nat.add_comm d, Nat.add_assoc]
  exact (aux (d+1)).trans (Ideal.mul_le_right.trans hd)

lemma Budget.mono {J I : Ideal R} {d : ℕ} (hi : Budget I d) (h : J ≤ I) : Budget J d :=
  (Ideal.pow_right_mono h _).trans hi

lemma budget_sup {ι : Type*} (s : Finset ι) (J : ι → Ideal R) (d : ι → ℕ)
    (h : ∀ i ∈ s, Budget (J i) (d i)) :
    Budget (s.sup J) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Budget]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact squeeze h.1 _ _ (le_trans (ih h.2) bot_le)

private def Control (J : Ideal R) (n : ℕ) (p : R[X]) : Prop :=
  ∀ i ≤ n, p.coeff (n-i) ∈ J^i

private lemma peel {J : Ideal R} {d n : ℕ} {p : R[X]} (hd : Budget J d)
    (lead : p.coeff n = 1) (x : R)
    (h : Control J (n+1) (p * (X - C x))) :
    Budget (J ⊔ Ideal.span {x}) (d+n) ∧ Control (J ⊔ Ideal.span {x}) n p := by
  let K := J ⊔ Ideal.span {x}
  have sub : J ≤ K := le_sup_left
  have hx : x ∈ K := (K.span_singleton_le_iff_mem).mp le_sup_right
  -- Coefficients of p, from the top degree n down; padded at the end by zero.
  -- The same recursion both controls b and hits a root relation when reaching that zero.
  let b (i : ℕ) := (p * X).coeff (n+1-i)
  have init : b 0 = 1 := by simpa [b]
  have recu i (hi : i ≤ n) : b (i+1) - b i * x ∈ K^i * J := by
    have r := h (i+1) (by omega)
    rw [mul_sub, coeff_sub, coeff_mul_C, pow_succ] at r
    have ee : b i = p.coeff (n+1-(i+1)) := by
      rw [← coeff_mul_X, show n+1-(i+1)+1=n+1-i by omega]
    rw [ee]
    exact Ideal.mul_mono (Ideal.pow_right_mono sub _) le_rfl r
  constructor
  · apply squeeze hd
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have aux i (hi : i ≤ n) : x^(i+1) - b (i+1) ∈ K^i * J := by
      induction i with
      | zero => simpa [init] using (K^0 * J).neg_mem (recu 0 hi)
      | succ i ih =>
        have temp := Ideal.mul_mem_mul (ih (by omega)) hx
        rw [mul_right_comm _ J, ← pow_succ, sub_mul, ← pow_succ] at temp
        simpa using (K^(i+1) * J).sub_mem temp (recu _ hi)
    simpa [b] using aux n le_rfl
  · have aux i (hi : i ≤ n) : b i ∈ K^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        have temp := Ideal.mul_mono le_rfl sub (recu i (by omega))
        simpa using (K^i * K).add_mem temp (Ideal.mul_mem_mul (ih (by omega)) hx)
    intro i hi
    rw [← coeff_mul_X, show n-i+1=n+1-i by omega]
    exact aux i hi

variable {ι : Type*} [Nontrivial R] (x : ι → R)

lemma root_degree (s : Finset ι) : (∏ i ∈ s, (X - C (x i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

private lemma triangular (s : Finset ι) (J : Ideal R) (d : ℕ) (hd : Budget J d)
    (h : Control J s.card (∏ i ∈ s, (X - C (x i)))) :
    Budget (J ⊔ s.sup fun i => Ideal.span {x i}) (d + s.card.choose 2) := by
  classical
  induction s using Finset.induction_on generalizing J d with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, mul_comm] at h
    have lead : (∏ i ∈ s, (X - C (x i))).coeff s.card = 1 := by
      rw [← root_degree x]
      exact (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).coeff_natDegree
    obtain ⟨hd', h'⟩ := peel hd lead (x a) h
    rw [Finset.card_insert_of_notMem ha, Nat.choose, Nat.choose_one_right, ← add_assoc,
      Finset.sup_insert, ← sup_assoc]
    exact ih _ _ hd' h'

theorem budget_roots (s : Finset ι) (eqn : ∏ i ∈ s, (X - C (x i)) = X ^ s.card) :
    Budget (s.sup fun i => Ideal.span {x i}) (s.card.choose 2) := by
  suffices h : Control (⊥ : Ideal R) s.card (X ^ s.card) by
    rw [← eqn] at h
    simpa using triangular x s ⊥ 0 (by simp [Budget]) h
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_pow, ite_eq_right (by omega)]
    exact Ideal.zero_mem _

end Artin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
