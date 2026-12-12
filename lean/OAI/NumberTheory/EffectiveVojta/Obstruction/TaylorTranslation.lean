module

public import Mathlib.Data.Int.ModEq
public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-!
# Translation with precision gain

Translation by multiples of ℓ mixes high Taylor coefficients down into low
ones, but with corresponding powers of ℓ. Thus knowing coefficients through `J` is
enough to translate **modulo ℓ^b**, restricting output order to `D ≤ J-b`.
This truncated translation is represented by an integer matrix, and its entries may be
taken small (modulo ℓ^b).
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {D J b : ℕ} {ℓ : ℤ}

private lemma drop_coeff {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) (k n : σ →₀ ℕ) (c : ℤ)
    (hk : k.degree + b ≤ n.degree) :
    ℓ ^ b ∣ coeff k (translate a (monomial n c)) := by
  have hn : b ≤ (n - k).degree := by
    have := Finsupp.degree_mono (le_tsub_add : n ≤ n - k + k)
    rw [map_add] at this
    omega
  rw [coeff_translate_monomial]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow ℓ hn).trans ?_) _
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (ha i) _

variable [Finite σ]

/-- Truncated translation taking coefficient rows through order `J`
to coefficient rows through order `D`, modulo `ℓ ^ b`. -/
public theorem shift_matrix (h : D + b ≤ J) (hℓ : 0 < ℓ)
    {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) :
    ∃ M : Matrix (Mon σ J) (Mon σ D) ℤ, (∀ j k, |M j k| ≤ ℓ ^ b) ∧
      ∀ (p : MvPolynomial σ ℤ) k,
        ∑ j, coeff j.val p * M j k ≡ coeff k.val (translate a p) [ZMOD ℓ ^ b] := by
  let M : Matrix (Mon σ J) (Mon σ D) ℤ :=
    .of fun j k ↦ coeff k.val (translate a (monomial j.val 1)) % (ℓ ^ b)
  refine ⟨M, ?_, ?_⟩
  · intro j k
    have hpos : 0 < ℓ ^ b := Int.pow_pos hℓ
    simp only [M, Matrix.of_apply]
    rw [abs_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact (Int.emod_lt_of_pos _ hpos).le
  intro p k
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coeff_add_apply, add_mul, Finset.sum_add_distrib, map_add]
    exact hp.add hq
  | monomial n c =>
    classical
    by_cases hn : n.degree ≤ J
    · let j : Mon σ J := ⟨n, hn⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · have e : coeff k.val (translate a (monomial n c)) =
            c * coeff k.val (translate a (monomial n 1)) := by
          rw [coeff_translate_monomial, coeff_translate_monomial, mul_one, ← mul_assoc,
            mul_comm c]
        rw [coeff_monomial_apply, ite_eq_left rfl, e]
        exact (Int.mod_modEq _ _).mul_left _
      · intro x _ hx
        have hne : n ≠ x.val := Ne.symm (fun he ↦ hx (Mon.ext he))
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]
    · rw [Finset.sum_eq_zero]
      · exact (Int.modEq_zero_iff_dvd.mpr (drop_coeff ha _ _ _
          (((Nat.add_le_add_right k.le b).trans h).trans (le_of_not_ge hn)))).symm
      · intro x _
        have hne : n ≠ x.val := fun he ↦ hn (he ▸ x.le)
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
