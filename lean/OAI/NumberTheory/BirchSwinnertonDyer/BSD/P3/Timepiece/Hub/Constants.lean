module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue

/-!
# Finite constant fields and additive polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Common.Hodge Polynomial

variable {p : Nat.Primes} {m : ℕ}

/-- Constants at period m. -/
def Fq (p : Nat.Primes) (m : ℕ) : Subfield (k0 p) :=
  (iterateFrobenius (k0 p) p m).eqLocusField (RingHom.id _)

lemma mem_Fq {a : k0 p} : a ∈ Fq p m ↔ a ^ (p : ℕ) ^ m = a := Iff.rfl

lemma card_Fq (p : Nat.Primes) {m : ℕ} (hm : 0 < m) :
    Nat.card (Fq p m) = (p : ℕ)^m := by
  let f : (k0 p)[X] := X^(p : ℕ)^m - X
  have h0 : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hm.ne' p.2.one_lt
  have hs : f.Separable := by
    rw [separable_def']
    refine ⟨0, -1, ?_⟩
    simp [f, derivative_X_pow, hm.ne', CharP.cast_eq_zero]
  have h : (Fq p m : Set (k0 p)) = f.rootSet (k0 p) := by
    ext x
    rw [mem_rootSet, and_iff_right h0]
    change x ∈ Fq p m ↔ _
    simp [mem_Fq, f, sub_eq_zero]
  change Nat.card ↑(Fq p m : Set (k0 p)) = _
  rw [h, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hm.ne' p.2.one_lt

lemma finite_Fq (p : Nat.Primes) {m : ℕ} (hm : 0 < m) : Finite (Fq p m) :=
  (Nat.card_pos_iff.mp (by rw [card_Fq p hm]; exact pow_pos p.2.pos _)).2

section

variable {A : Type*} [Field A] [CharP A p]

lemma as_sum (m : ℕ) (x : A) :
    ∑ i ∈ Finset.range m, (x ^ (p : ℕ) - x) ^ (p : ℕ) ^ i =
      x ^ (p : ℕ) ^ m - x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, sub_pow_char_pow, ← pow_mul, pow_succ']
    abel

lemma as_trace (m : ℕ) (x : A) :
    (∑ i ∈ Finset.range m, x ^ (p : ℕ) ^ i) ^ (p : ℕ) -
      (∑ i ∈ Finset.range m, x ^ (p : ℕ) ^ i) = x ^ (p : ℕ) ^ m - x := by
  rw [← as_sum]
  simp only [sub_pow_char_pow, pow_right_comm x (p : ℕ),
    Finset.sum_sub_distrib]
  congr 1
  exact _root_.map_sum (frobenius A p) _ _

/-- Solvability for higher Frobenius powers follows by a finite character sum. -/
lemma as_surjective (κ : k0 p →+* A) (h : ∀ a : A, ∃ b, b ^ (p : ℕ) - b = a)
    (hm : 0 < m) (x : A) : ∃ y, y ^ (p : ℕ) ^ m - y = x := by
  classical
  have := finite_Fq p hm
  let := Fintype.ofFinite (Fq p m)
  let e := κ.comp (Fq p m).subtype
  choose y hy using fun c : (Fq p m)ˣ => h (e c * x)
  refine ⟨-∑ c : (Fq p m)ˣ, (e c)⁻¹ * y c, ?_⟩
  change iterateFrobenius A p m _ - _ = x
  rw [_root_.map_neg, _root_.map_sum, show ∀ a b : A, -a - -b = -(a-b) by intros; abel,
    neg_eq_iff_eq_neg, ← Finset.sum_sub_distrib]
  have eq (c : (Fq p m)ˣ) :
      iterateFrobenius A p m ((e c)⁻¹ * y c) - (e c)⁻¹ * y c =
        ∑ i ∈ Finset.range m, e ((c : Fq p m) ^ ((p : ℕ) ^ i - 1)) *
          x ^ (p : ℕ) ^ i := by
    have he : e c ^ (p : ℕ)^m = e c := by
      rw [← _root_.map_pow]
      exact congrArg e (Subtype.ext (mem_Fq.mp c.val.property))
    rw [iterateFrobenius_def, mul_pow, inv_pow, he, ← mul_sub, ← as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, mul_pow, ← mul_assoc, _root_.map_pow,
      pow_sub₀ _ (show e c ≠ 0 by simp), pow_one, mul_comm (e c)⁻¹]
    exact Nat.succ_le_of_lt (pow_pos p.2.pos _)
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← _root_.map_sum, FiniteField.sum_pow_units]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
  · simp
  · intro i hi hi0
    rw [Fintype.card_eq_nat_card, card_Fq p hm, _root_.ite_eq_right, map_zero, zero_mul]
    intro hd
    have h1 := one_lt_pow₀ p.2.one_lt hi0
    have h2 := pow_lt_pow_right₀ p.2.one_lt (Finset.mem_range.mp hi)
    have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hd
    omega

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
