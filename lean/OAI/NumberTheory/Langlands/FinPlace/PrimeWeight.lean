module

public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.PlacesFrobenius

/-! Place weights above a rational prime. -/

public section

namespace OAI.NumberTheory.Langlands.FinPlace
open Finset

variable (K : Type) [Field K] [NumberField K]

lemma over_rat (v : FinPlace ℚ) :
    v.over (algebraMap ℚ K) = placesOver K v.p := by
  ext w
  simp only [mem_over, mem_placesOver]
  rw [← p_injective.eq_iff, p_restrict]

lemma sum_weight_placesOver (p : Nat.Primes) :
    ∑ v ∈ placesOver K p, v.toPlace.weight = 1 := by
  have h := (ratEquiv.symm p).sum_weight_over (algebraMap ℚ K)
  rwa [over_rat, p_ratEquiv_symm, Place.weight_rat] at h

lemma sum_weight_abovePrime (p : Nat.Primes) :
    ∑ v : AbovePrime K p, v.val.toPlace.weight = 1 :=
  Eq.trans (sum_subtype (placesOver K p) (by simp) (fun v => v.toPlace.weight)).symm
    (sum_weight_placesOver K p)

variable {K} [IsGalois ℚ K]

lemma weight_eq_of_p_eq {v w : FinPlace K} (h : v.p = w.p) :
    v.toPlace.weight = w.toPlace.weight := by
  have he : v.restrict (algebraMap ℚ K) = w.restrict (algebraMap ℚ K) := by
    rw [restrict_rat, restrict_rat, h]
  obtain ⟨σ, rfl⟩ := exists_smul_eq he
  exact (v.toPlace.weight_smul σ).symm

lemma weight_eq_inv_card (v : FinPlace K) :
    v.toPlace.weight = ((placesOver K v.p).card : ℝ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_weight_placesOver K v.p]
  exact sum_congr rfl fun w hw => (weight_eq_of_p_eq (by simpa using hw)).symm

end OAI.NumberTheory.Langlands.FinPlace
