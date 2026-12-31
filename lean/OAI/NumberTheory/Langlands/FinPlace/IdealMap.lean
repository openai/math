module

public import OAI.NumberTheory.Langlands.IntegralAction
public import OAI.NumberTheory.Langlands.FinPlace.Valuation

/-! Extension of ideals to completed local rings. -/

public noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

lemma comap_maximalIdeal_pow (n : ℕ) :
    Ideal.comap (algebraMap (𝓞 K) (integers v.Comp)) (maximalIdeal (integers v.Comp) ^ n)
      = v.asIdeal ^ n := by
  ext x
  rw [Ideal.mem_comap, integers.mem_maximalIdeal_pow, mem_pow_iff_ord]
  rfl

lemma comap_maximalIdeal :
    Ideal.comap (algebraMap (𝓞 K) (integers v.Comp)) (maximalIdeal (integers v.Comp))
      = v.asIdeal := by simpa using v.comap_maximalIdeal_pow 1

lemma map_ideal {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Ideal.map (algebraMap (𝓞 K) (integers v.Comp)) I =
      maximalIdeal (integers v.Comp) ^ multiplicity v.asIdeal I := by
  let e := multiplicity v.asIdeal I
  let J := I.map (algebraMap (𝓞 K) (integers v.Comp))
  have h (n : ℕ) : J ≤ maximalIdeal (integers v.Comp) ^ n ↔ n ≤ e := by
    rw [show J = I.map _ from rfl, Ideal.map_le_iff_le_comap, v.comap_maximalIdeal_pow,
      ← Ideal.dvd_iff_le, (v.finiteMultiplicity hI).pow_dvd_iff_le_multiplicity]
  obtain ⟨x, hx, ho⟩ := SetLike.not_le_iff_exists.mp ((h (e+1)).not.mpr (Nat.not_succ_le_self _))
  rw [integers.mem_maximalIdeal_pow] at ho
  have le (a : WithTop ℤ) (ha : ¬ ↑(e+1 : ℕ) ≤ a) : a ≤ e := by
    cases a with
    | top => exact (ha le_top).elim
    | coe i =>
      have : i < (e : ℤ)+1 := by exact_mod_cast lt_of_not_ge ha
      exact_mod_cast (show i ≤ (e : ℤ) by omega)
  refine le_antisymm ((h e).mpr le_rfl) (fun y hy => J.mem_of_dvd ?_ hx)
  rw [integers.mem_maximalIdeal_pow] at hy
  exact integers.dvd_iff.mpr ((le _ ho).trans hy)

lemma map_asIdeal :
    Ideal.map (algebraMap (𝓞 K) (integers v.Comp)) v.asIdeal =
      maximalIdeal (integers v.Comp) := by
  rw [v.map_ideal v.ne_bot, multiplicity_self (v.finiteMultiplicity v.ne_bot), pow_one]

end OAI.NumberTheory.Langlands.FinPlace
