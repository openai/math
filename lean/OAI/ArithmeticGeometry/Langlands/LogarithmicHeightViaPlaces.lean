module

public import OAI.NumberTheory.Langlands.WeilHeight
public import OAI.NumberTheory.Langlands.PlacesLocal

import OAI.ArithmeticGeometry.Langlands.HeightProof.BaseChange
import OAI.NumberTheory.Langlands.FinPlace.MathlibFinite
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.Place.Finprod

/-!
# Absolute logarithmic height via places

For computing the height in any number field. The weights in this sum use
absolute values extending the ordinary ones on ℚ.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open _root_.NumberField Filter Real Place

variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]

theorem weilHeight_places (f : K →+* L) (x : K) :
    (fun v : Place K => (absDegree v.Comp : ℝ) * log (max 1 (v.abv x))).HasFiniteSupport ∧
    weilHeight (f x) =
      (∑ᶠ v : Place K, absDegree v.Comp * log (max 1 (v.abv x))) / Module.finrank ℚ K := by
  have hs : ∀ᶠ v : Place K in cofinite,
      (absDegree v.Comp : ℝ) * log (max 1 (v.abv x)) = 0 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    filter_upwards [eventually_abv_eq_one hx] with v hv
    simp [hv]
  refine ⟨eventually_cofinite.mp hs, ?_⟩
  rw [HeightProof.weilHeight_map, HeightProof.weilHeight_eq, NumberField.logHeight₁_eq,
    finsum_split _ (eventually_cofinite.mp hs)]
  congr 2
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [v.absDegree_comp, ← abv_infinite, posLog_eq_log_max_one (AbsoluteValue.nonneg _ _)]
  · rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v => ?_
    rw [← FinPlace.coe_modulus_alg, coe_modulus, Place.norm_algebraMap, posLog_pow,
      posLog_eq_log_max_one (AbsoluteValue.nonneg _ _)]

end OAI.ArithmeticGeometry.Langlands
