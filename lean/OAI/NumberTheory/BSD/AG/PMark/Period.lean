module
public import OAI.NumberTheory.RankCircuits.EC.Torus

/-!
# Period for torsion powers

We impose `pmarkPeriod P ∣ n`, ensuring `n[O]` can be translated via a
deck action for multiplication by `addOrderOf P`. Extra factor two
is convenient for Gaussian substitutions and inversion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open RankCircuits.EC

def pmarkPeriod (P : Pt) : ℕ := 2 * addOrderOf P ^ 2

@[simp] theorem pmarkPeriod_zero : pmarkPeriod 0 = 2 := by
  simp [pmarkPeriod]

@[simp] theorem pmarkPeriod_neg (P : Pt) : pmarkPeriod (-P) = pmarkPeriod P := by
  rw [pmarkPeriod, pmarkPeriod, addOrderOf_neg]

theorem two_dvd_pmarkPeriod (P : Pt) : 2 ∣ pmarkPeriod P := dvd_mul_right ..

theorem pmarkPeriod_pos {P : Pt} (h : IsOfFinAddOrder P) : 0 < pmarkPeriod P :=
  Nat.mul_pos (by decide) (Nat.pow_pos (addOrderOf_pos_iff.mpr h))

theorem isOfFinAddOrder_of_pmarkPeriod {P : Pt} {n : ℕ} (h : pmarkPeriod P ∣ n)
    (hn : 0 < n) : IsOfFinAddOrder P := by
  refine addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero ?_)
  intro hf
  have : n = 0 := by simpa [pmarkPeriod, hf] using h
  exact hn.ne' this

theorem pmarkPeriod_dvd {P : Pt} {k : ℕ} (h : k • P = 0) :
    pmarkPeriod P ∣ 2*k^2 :=
  mul_dvd_mul_left _
    (pow_dvd_pow_of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h) _)

theorem exists_pmark_labels :
    ∃ P : ℤ → Pt, Function.Injective P ∧ (∀ i, P (-i) = -P i) ∧ P 0 = 0 ∧
      ∀ i, IsOfFinAddOrder (P i) := by
  choose x hx using fun n : ℕ => exists_order (2*n+1) (by omega)
  let P (i : ℤ) : Pt := if 0 ≤ i then x i.natAbs else -x i.natAbs
  have ho (i : ℤ) : addOrderOf (P i) = 2*i.natAbs+1 := by
    by_cases hi : 0 ≤ i <;> simp [P, hi, addOrderOf_neg, hx]
  have hz : P 0 = 0 := by
    simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (show addOrderOf (P 0) ∣ 1 by simp [ho])
  have hn (i : ℤ) : P (-i) = -P i := by
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · simp [P, hi.le, hi.not_ge]
    · simp [hz]
    · simp [P, hi.not_ge, hi.le]
  refine ⟨P, ?_, hn, hz, fun i => addOrderOf_pos_iff.mp (by rw [ho]; omega)⟩
  intro i j hij
  have h := congr_arg addOrderOf hij
  rw [ho, ho] at h
  rcases show i = j ∨ i = -j by omega with h|rfl
  · exact h
  rw [hn] at hij
  have ht : addOrderOf (P j) ≤ 2 := by
    apply Nat.le_of_dvd (by decide)
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, two_smul]
    exact (congr_arg (fun t => t + P j) hij.symm).trans (neg_add_cancel _)
  rw [ho] at ht
  omega

end OAI.NumberTheory.BSD
