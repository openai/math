module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Completeness of ordinary power series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open PowerSeries IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma ps_max {f : R⟦X⟧} : f ∈ maximalIdeal _ ↔ constantCoeff f ∈ maximalIdeal _ :=
  not_congr PowerSeries.isUnit_iff_constantCoeff

lemma ps_max_pow {f : R⟦X⟧} {n : ℕ} :
    f ∈ maximalIdeal _ ^ n ↔ ∀ i, coeff i f ∈ maximalIdeal _ ^ (n-i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ, ← smul_eq_mul]
      intro h i
      refine Submodule.smul_induction_on h ?_ ?_
      · intro a ha b hb
        rw [smul_eq_mul, coeff_mul]
        apply Submodule.sum_mem
        rintro ⟨j,k⟩ h
        have : j+k=i := Finset.mem_antidiagonal.mp h
        have hm : coeff k b ∈ maximalIdeal _ ^ (1-k) := by
          cases k with
          | zero => simpa [coeff_zero_eq_constantCoeff] using ps_max.mp hb
          | succ k => simp
        have hprod := Ideal.mul_mem_mul (ih.mp ha j) hm
        rw [← pow_add] at hprod
        exact Ideal.pow_le_pow_right (by omega) hprod
      · intro a b ha hb
        rw [map_add]; exact add_mem ha hb
    · intro h
      rw [eq_shift_mul_X_add_const f]
      apply add_mem
      · rw [pow_succ]
        refine Ideal.mul_mem_mul (ih.mpr fun i => ?_) (ps_max.mpr (by simp))
        simpa using h (i+1)
      · have he : (maximalIdeal R).map C ≤ maximalIdeal _ :=
          Ideal.map_le_iff_le_comap.mpr fun x hx => ps_max.mpr (by simpa)
        apply Ideal.pow_right_mono he
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem C (by simpa [coeff_zero_eq_constantCoeff] using h 0)

section Ring
variable {S : Type*} [CommRing S] {I : Ideal S}

lemma haus_iff : IsHausdorff I S ↔ ∀ x : S, (∀ n : ℕ, x ∈ I^n) → x = 0 := by
  simp only [isHausdorff_iff, SModEq.zero, smul_eq_mul, Ideal.mul_top]

lemma prec_iff : IsPrecomplete I S ↔ ∀ f : ℕ → S, (∀ {m n}, m ≤ n → f m - f n ∈ I^m) →
    ∃ x, ∀ n, f n - x ∈ I^n := by
  simp only [isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

end Ring

variable (R)

lemma haus_ps (h : IsHausdorff (maximalIdeal R) R) :
    IsHausdorff (maximalIdeal R⟦X⟧) R⟦X⟧ := by
  apply haus_iff.mpr
  intro f hf
  ext i
  rw [map_zero]
  apply haus_iff.mp h
  intro n
  simpa using ps_max_pow.mp (hf (n+i)) i

lemma prec_ps (h : IsPrecomplete (maximalIdeal R) R) :
    IsPrecomplete (maximalIdeal R⟦X⟧) R⟦X⟧ := by
  apply prec_iff.mpr
  intro f hf
  have aux (i : ℕ) : ∃ x, ∀ n, coeff i (f (n+i)) - x ∈ maximalIdeal _ ^ n := by
    apply prec_iff.mp h (fun n => coeff i (f (n+i)))
    intro m n hmn
    simpa using ps_max_pow.mp (hf (Nat.add_le_add_right hmn i)) i
  choose x hx using aux
  refine ⟨mk x, fun n => ps_max_pow.mpr fun i => ?_⟩
  rw [map_sub, coeff_mk]
  by_cases hi : i ≤ n
  · simpa [Nat.sub_add_cancel hi] using hx i (n-i)
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]

lemma adic_ps [h : IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal R⟦X⟧) R⟦X⟧ where
  toIsHausdorff := haus_ps R h.toIsHausdorff
  toIsPrecomplete := prec_ps R h.toIsPrecomplete

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
