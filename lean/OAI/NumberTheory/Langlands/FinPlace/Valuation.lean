module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.Uniformizer

/-! Comparison of local and global valuations. -/

public noncomputable section

open NumberField WithZero WithZeroMulInt

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

private lemma abv_zpow (x : K) (n : ℤ) (hx : v.valuation K x = exp n) :
    v.toPlace.abv x = (v.scale : ℝ) ^ n := by
  rw [abv_eq, hx, toNNReal_neg_apply _ exp_ne_zero]
  exact NNReal.coe_zpow _ _

private lemma gap (x : v.Comp) : ‖x‖ ≤ (v.scale : ℝ)⁻¹ ∨ 1 ≤ ‖x‖ := by
  refine v.toPlace.denseRange.induction_on x
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm)) (fun y => ?_)
  rw [Place.norm_algebraMap]
  rcases eq_or_ne y 0 with rfl | hy
  · left; rw [map_zero]; positivity
  rw [v.abv_zpow y _ (exp_log ((map_ne_zero _).mpr hy)).symm]
  have hs : 1 < (v.scale : ℝ) := v.one_lt_scale
  rcases lt_or_ge (log (v.valuation K y)) 0 with h | h
  · left
    simpa using (zpow_right_strictMono₀ hs).monotone (Int.le_sub_one_of_lt h)
  · right
    simpa using (zpow_right_strictMono₀ hs).monotone h

lemma norm_uniformizer_comp :
    ‖(uniformizer v.Comp : v.Comp)‖ = (v.scale : ℝ)⁻¹ := by
  refine le_antisymm ((v.gap _).resolve_right (norm_uniformizer_lt_one _).not_ge) ?_
  obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer K
  have he : ‖algebraMap K v.Comp x‖ = (v.scale : ℝ)⁻¹ := by
    rw [Place.norm_algebraMap, v.abv_zpow _ _ hx, zpow_neg_one]
  rw [← he, ← ord_le_ord, ord_uniformizer]
  have hs (n : WithTop ℤ) : 0 < n → 1 ≤ n := by
    cases n with
    | top => exact fun _ => le_top
    | coe n => exact_mod_cast (show 0 < n → 1 ≤ n by omega)
  apply hs
  rw [ord_pos, he]
  exact inv_lt_one_of_one_lt₀ v.one_lt_scale

lemma ord_algebraMap_of_valuation (x : K) (n : ℤ) (hx : v.valuation K x = exp (-n)) :
    ord v.Comp (algebraMap K v.Comp x) = n := by
  apply (ordRadius_strictAnti v.Comp).injective
  rw [ordRadius_ord, Place.norm_algebraMap, v.abv_zpow _ _ hx, zpow_neg,
    ordRadius_coe, v.norm_uniformizer_comp, inv_zpow]

lemma ord_alg {x : K} (hx : x ≠ 0) :
    ord v.Comp (algebraMap K v.Comp x) = ↑(-log (v.valuation K x)) := by
  exact v.ord_algebraMap_of_valuation _ _
    (by rw [neg_neg, exp_log ((map_ne_zero _).mpr hx)])

lemma ordInt_alg (x : K) :
    ordInt (algebraMap K v.Comp x) = -log (v.valuation K x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [ordInt, v.ord_alg hx]
  rfl

lemma ord_alg_int {x : 𝓞 K} (hx : x ≠ 0) :
    ord v.Comp (algebraMap K v.Comp x) = multiplicity v.asIdeal (Ideal.span {x}) := by
  have h := v.ord_algebraMap_of_valuation (algebraMap (𝓞 K) K x)
    (multiplicity v.asIdeal (Ideal.span {x}))
    (by rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx])
  exact_mod_cast h

lemma ord_comp_p :
    ord v.Comp (v.p.val : v.Comp) = v.absRamIdx := by
  simpa [absRamIdx] using v.ord_alg_int (Nat.cast_ne_zero.mpr v.p.property.ne_zero)

lemma finiteMultiplicity {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    FiniteMultiplicity v.asIdeal I :=
  .of_not_isUnit (by simpa using v.isPrime.ne_top) hI

lemma mem_pow_iff_ord (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ ↑n ≤ ord v.Comp (algebraMap K v.Comp x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [v.ord_alg_int hx, ← Ideal.dvd_span_singleton,
    (v.finiteMultiplicity (mt Ideal.span_singleton_eq_bot.mp hx)).pow_dvd_iff_le_multiplicity]
  norm_cast

end OAI.NumberTheory.Langlands.FinPlace
