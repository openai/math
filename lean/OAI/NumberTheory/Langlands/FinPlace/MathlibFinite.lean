module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-! Comparison with the Mathlib finite-place absolute value. -/

public section

open NumberField WithZeroMulInt

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

lemma coe_modulus_alg (x : K) :
    (modulus v.Comp (algebraMap K _ x) : ℝ) =
      (FinitePlace.equivHeightOneSpectrum.symm v) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [coe_modulus_eq_zpow ((map_ne_zero _).mpr hx), resCard_comp, ordInt_alg, neg_neg,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  conv_rhs =>
    rw [← WithZero.exp_log ((map_ne_zero (v.valuation K)).mpr hx),
      toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  rfl

end OAI.NumberTheory.Langlands.FinPlace
