module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.AbsoluteIndices

import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PadicIndices

/-!
# Absolute different bound

We use the coarse trace-loss bound via degree. For Galois number
fields the resulting inequality can use the global degree.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open Module

theorem absDiffExp_lt_degree (p : ℕ) [hp : Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K] :
    absDiffExp K < absRamIndex K * (1 + (absDegree K).factorization p) := by
  rw [absDiffExp_eq K p, absRamIndex_eq K p, absDegree_eq_padic_finrank p]
  have h := traceLoss_le_finrank ℚ_[p] K
  let n := finrank ℚ_[p] K
  have := LocalFld.finiteDimensional ℚ_[p] K
  have hn : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast (finrank_pos (M := K) (R := ℚ_[p])).ne'
  have he : ordInt (n : ℚ_[p]) = n.factorization p := by
    apply WithTop.coe_injective
    rw [coe_ordInt hn, ord_padic p hn, Padic.valuation_natCast, Nat.factorization_def _ hp.out]
  rw [← map_natCast (algebraMap ℚ_[p] K), ordInt_algebraMap, he] at h
  rw [← Nat.add_one_le_iff, diffExp_add_one, mul_add, mul_one, add_comm (ramIndex _ _)]
  exact Nat.add_le_add_right (by exact_mod_cast h) _

namespace FinPlace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)

theorem absDegree_dvd_finrank : absDegree v.Comp ∣ finrank ℚ K := by
  rw [absDegree_comp, ← ramIdx_rat, ← inertiaDeg_rat, ← card_decomp,
    ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _

theorem absDiffExp_lt :
    absDiffExp v.Comp < v.absRamIdx * (1 + (finrank ℚ K).factorization v.p.val) := by
  have h := absDiffExp_lt_degree v.p.val v.Comp
  rw [absRamIndex_eq _ v.p.val, ramIndex_padic_comp] at h
  have hd : (absDegree v.Comp).factorization ≤ (finrank ℚ K).factorization :=
    (Nat.factorization_le_iff_dvd (absDegree_pos _).ne' finrank_pos.ne').mpr
      v.absDegree_dvd_finrank
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hd v.p.val) _))

theorem absDiffExp_le :
    absDiffExp v.Comp ≤ v.absRamIdx * (1 + (finrank ℚ K).factorization v.p.val) :=
  v.absDiffExp_lt.le

theorem absDiffExp_rat_null (v : FinPlace ℚ) : absDiffExp v.Comp = 0 := by
  have h := absDiffExp_lt_degree v.p.val v.Comp
  rw [absRamIndex_eq _ v.p.val, ramIndex_padic_comp, absDegree_comp] at h
  simpa using h

end FinPlace
end OAI.NumberTheory.Langlands
