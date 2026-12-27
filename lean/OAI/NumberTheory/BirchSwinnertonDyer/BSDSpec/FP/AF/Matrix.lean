module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Basic

/-!
# FP approximation of determinants and cofactors

By computing these objects exactly on high-precision input approximations.
Precision budgets come out unary and FP, since they only have to absorb
factorial loss and per-entry magnitude bounds in *bits*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

namespace AF

open Finset

variable {K L : Type} [NormedField L]

lemma det_error {d b n : ℕ} {A B : Matrix (Fin d) (Fin d) L}
    (hb : ∀ i j, ‖B i j‖ ≤ 2 ^ b)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ ulp (n+d*d+(b+2)*d)) :
    ‖A.det - B.det‖ ≤ ulp n := by
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun _ => ulp (n+d*d)) _ ?_).trans ?_
  · intro σ _
    have hs : ‖((σ.sign : ℤ) : L)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
    rw [← mul_sub, norm_mul, hs, one_mul]
    refine (prod_error _ (fun i _ => hb (σ i) i) (fun i _ => he (σ i) i)).trans_eq ?_
    rw [card_univ, Fintype.card_fin, pay_bits]
  · rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    apply le_trans _ (pay_bits (d*d) n).le
    apply mul_le_mul_of_nonneg_right _ (ulp_pos _).le
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow d).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le d)

variable [Field K] [Code K] {ι : K →+* L} {α : Type} [Code α]
  {d : α → ℕ} {a : α → ℕ → ℕ → L}
  {i j : α → ℕ}

lemma sizeSquare [Budgeted ι]
    (ha : AF ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) (hd : F d) :
    ∃ b : α → ℕ, F b ∧ ∀ x, ∀ i < d x, ∀ j < d x, ‖a x i j‖ ≤ 2 ^ b x := by
  obtain ⟨b, hb, h⟩ := ha.size
  refine ⟨fun x => ∑ i ∈ range (d x), ∑ j ∈ range (d x), b (x, i, j),
    ?_, fun x i hi j hj => (h (x, i, j)).trans ?_⟩
  · with_reducible_and_instances fun_prop
  · apply pow_le_pow_right₀ (by norm_num)
    exact le_trans
      (single_le_sum (f := fun j => b (x, i, j)) (by intros; omega) (mem_range.mpr hj))
      (single_le_sum (f := fun i => ∑ j ∈ range (d x), b (x, i, j))
        (by intros; omega) (mem_range.mpr hi))

variable [Products K] [CharCoeffs K] [Budgeted ι]

@[fun_prop] lemma det (hd : F d)
    (ha : AF ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    AF ι (fun x => detN (d x) (a x)) := by
  obtain ⟨b, hb, h⟩ := ha.sizeSquare hd
  obtain ⟨g, hg, e⟩ := ha.approx
  apply of_approx (g := fun x => detN (d x.1)
    (fun i j => g ((x.1, i, j), x.2 + d x.1 * d x.1 + (b x.1+2)*d x.1)))
  · with_reducible_and_instances fun_prop
  · intro x n
    exact det_error (fun i j => h x _ i.isLt _ j.isLt) (fun i j => e (x, i, j) _)

@[fun_prop] lemma adj (hd : F d)
    (ha : AF ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) (hi : F i) (hj : F j) :
    AF ι (fun x => adjN (d x) (a x) (i x) (j x)) := by
  simp_rw [adjN_eq]
  with_reducible_and_instances fun_prop

/-- Applies e.g. with a lower bound on the determinant. In our real and complex cases, if entries are in `FE`,
reciprocal determinant is itself in `FE`, including singular cases. -/
@[fun_prop] lemma invN' (hd : F d)
    (ha : AF ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hd' : AF ι (fun x => (detN (d x) (a x))⁻¹)) (hi : F i) (hj : F j) :
    AF ι (fun x => invN (d x) (a x) (i x) (j x)) := by
  simp_rw [invN_eq, Ring.inverse_eq_inv]
  exact hd'.mul (adj hd ha hi hj)

end AF

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
