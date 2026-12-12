module

public import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Coefficient ring for local tag certificates

At a finite place we can construct certificates over the valuation ring in
the number field itself. (In particular we can use the same thermal fields
as in product-formula variations; no completion morphisms needed.) Package
a few corollaries of the place API in these terms.
-/

@[expose] public noncomputable section

open NumberField IsLocalRing WithZero

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Valuation ring at a finite place. -/
abbrev whole : ValuationSubring K := (v.valuation K).valuationSubring

lemma abv_whole_le_one (x : v.whole) : v.abv (x : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr x.property

/-- Inclusion of global integers into the coefficient ring. -/
def toWhole : 𝓞 K →+* v.whole :=
  (algebraMap (𝓞 K) K).codRestrict _ fun x => v.valuation_le_one x

@[simp] lemma coe_toWhole (x : 𝓞 K) : (v.toWhole x : K) = x := rfl

lemma residue_toWhole_eq_zero (x : 𝓞 K) :
    residue _ (v.toWhole x) = 0 ↔ x ∈ v.asIdeal := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact v.valuation_lt_one_iff_mem (K := K) x

/-- At unramified places, congruence mod the maximal ideal implies congruence mod `p`. -/
lemma resPrime_dvd_whole (he : v.e = 1) (x : v.whole) (hx : residue _ x = 0) :
    (v.resPrime.val : v.whole) ∣ x := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← exp_zero] at hx
  apply (Valuation.valuationSubring.integers _).dvd_of_le
  rw [map_natCast, valuation_resPrime, he, Nat.cast_one]
  change v.valuation K (x : K) ≤ _
  generalize v.valuation K (x : K) = z at hx ⊢
  by_cases hz : z = 0
  · simp [hz]
  rw [← exp_log hz, exp_lt_exp] at hx
  rw [← exp_log hz, exp_le_exp]
  omega

end OAI.NumberTheory.Transcendence.Arith.FinPlace
