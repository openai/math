module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Finsum
import Mathlib.NumberTheory.NumberField.ProductFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProductImpl

/-!
# Product formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField Filter

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma IPlace.norm_pow_localDegree (v : IPlace K) (x : K) :
    ‖algebraMap K v.Completion x‖ ^ v.localDegree =
      v.toInfinite x ^ v.toInfinite.mult := by
  rw [v.norm_eq, v.localDegree_eq_mult]

namespace FPlace

lemma norm_pow_localDegree (v : FPlace K) (x : K) :
    ‖algebraMap K v.Completion x‖ ^ v.localDegree = FinitePlace.mk v.toPrime x := by
  exact ProductImpl.norm_pow_localDegree v x

/-- Identification with mathlib's normalized finite places. -/
def equivFinite : FPlace K ≃ FinitePlace K :=
  equivPrime.trans FinitePlace.equivHeightOneSpectrum.symm

lemma norm_pow_localDegree' (v : FPlace K) (x : K) :
    ‖algebraMap K v.Completion x‖ ^ v.localDegree = equivFinite v x :=
  v.norm_pow_localDegree x
lemma eventually_norm_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : FPlace K in cofinite, ‖algebraMap K v.Completion x‖ = 1 := by
  have h : ∀ᶠ w : FinitePlace K in cofinite, w x = 1 :=
    FinitePlace.hasFiniteMulSupport hx
  filter_upwards [equivFinite.injective.tendsto_cofinite.eventually h] with v hv
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) v.localDegree_pos.ne').mp
    ((v.norm_pow_localDegree' x).trans hv)

lemma eventually_norm_le_one (x : K) :
    ∀ᶠ v : FPlace K in cofinite, ‖algebraMap K v.Completion x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (eventually_norm_eq_one hx).mono fun _ => Eq.le

end FPlace

namespace Place

lemma eventually_norm_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ‖algebraMap K v.Completion x‖ = 1 :=
  eventually_cofinite_iff.mpr (FPlace.eventually_norm_eq_one hx)

lemma eventually_norm_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, ‖algebraMap K v.Completion x‖ ≤ 1 :=
  eventually_cofinite_iff.mpr (FPlace.eventually_norm_le_one x)

lemma eventually_modulus_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.modulus (algebraMap K v.Completion x) = 1 :=
  (eventually_norm_eq_one hx).mono fun v hv => by rw [modulus, hv, one_pow]

/-- Product formula; local degrees are the weights for our normalization. -/
lemma product_formula {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, ‖algebraMap K v.Completion x‖ ^ v.localDegree = 1 := by
  refine (finprod_split _ (eventually_modulus_eq_one hx)).trans ?_
  rw [mul_comm]
  have h := prod_abs_eq_one hx
  rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv IPlace.equivInfinite,
    ← finprod_comp_equiv FPlace.equivFinite] at h
  exact (congrArg₂ (· * ·)
    (finprod_congr fun v => v.norm_pow_localDegree x)
    (finprod_congr fun v => v.norm_pow_localDegree' x)).trans h

lemma product_formula_modulus {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.modulus (algebraMap K v.Completion x) = 1 :=
  product_formula hx

lemma product_formula_log (x : K) :
    ∑ᶠ v : Place K, (v.localDegree : ℝ) * Real.log ‖algebraMap K v.Completion x‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  simp_rw [← Real.log_pow]
  rw [← Real.log_finprod, product_formula hx, Real.log_one]
  exact fun v => v.modulus_pos ((map_ne_zero _).mpr hx)

lemma hasFiniteSupport_log_norm (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log ‖algebraMap K v.Completion x‖) := by
  change ∀ᶠ v : Place K in cofinite, _ = 0
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_norm_eq_one hx).mono fun v hv => by rw [hv, Real.log_one]

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
