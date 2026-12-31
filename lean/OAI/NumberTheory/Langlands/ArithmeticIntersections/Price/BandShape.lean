module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandRate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shape of the band rate
Upper bound and recovery from two lengths.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real NumberField NumberField.InfinitePlace

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

lemma beta_nonneg : 0 ≤ beta K := by
  unfold beta; positivity

lemma beta_le_one : beta K ≤ 1 := by
  rw [beta, div_le_one (Nat.cast_pos.mpr Module.finrank_pos)]
  exact_mod_cast (show nrRealPlaces K ≤ Module.finrank ℚ K from
    le_trans (Nat.le_add_right ..) (card_add_two_mul_card_eq_rank K).le)

variable {K} in
open NumberField.ComplexEmbedding in
lemma beta_of_isConj [IsGalois ℚ K] {φ : K →+* ℂ} {c : Gal(K/ℚ)}
    (hc : IsConj φ c) : (c = 1 ∧ beta K = 1) ∨ (c ≠ 1 ∧ beta K = 0) := by
  classical
  have hi (w : InfinitePlace K) : w.IsReal ↔ c = 1 := by
    obtain ⟨σ, hσ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ w.embedding
      (Subsingleton.elim ..)
    rw [InfinitePlace.isReal_iff, ← hσ]
    exact (isReal_comp_iff (f := σ.symm.toRingEquiv)).trans
      (not_iff_not.mp (isConj_ne_one_iff hc)).symm
  by_cases h : c = 1
  · left; refine ⟨h, ?_⟩
    have : nrComplexPlaces K = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun w => (not_isReal_iff_isComplex.mpr w.prop) ((hi w).mpr h)⟩
    have n := card_add_two_mul_card_eq_rank K
    rw [this, mul_zero, add_zero] at n
    rw [beta, n, div_self (Nat.cast_pos.mpr Module.finrank_pos).ne']
  · right; refine ⟨h, ?_⟩
    have : nrRealPlaces K = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun w => h ((hi w).mp w.prop)⟩
    simp [beta, this]

lemma bandArch_upper {β ℓ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 1) : bandArch β ℓ ≤ 200 * log (2 / ℓ) := by
  unfold bandArch
  set z := ℓ / 2
  dsimp only
  have hz : 0 < z := by positivity
  have hs := self_le_sinh_iff.mpr hz.le
  have hc : cosh z ≤ exp z := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -z ≤ z by linarith)]
  have hc' : cosh z ≤ 3 := le_trans (hc.trans (exp_le_exp.mpr
    (show z ≤ 1 by unfold z; linarith))) (by linarith [exp_one_lt_d9])
  have hm : β * log (cosh z) ≤ z := calc
    _ ≤ β * z := by gcongr; exact (log_le_iff_le_exp (cosh_pos z)).mpr hc
    _ ≤ z := mul_le_of_le_one_left hz.le hβ'
  have ht : (z + β * log (cosh z)) * (cosh z / sinh z) ≤ 6 := by
    rw [← mul_div_assoc, div_le_iff₀ (hz.trans_le hs)]
    calc
      _ ≤ (z + z) * 3 := by have := cosh_pos z; gcongr
      _ ≤ _ := by linarith
  have hs' : -log (sinh z) ≤ log (2 / ℓ) := by
    rw [show 2 / ℓ = z⁻¹ by simp [z], log_inv, neg_le_neg_iff]
    exact log_le_log hz hs
  have hp : 0 ≤ log (4 * π) := log_nonneg (by linarith [pi_gt_three])
  have ht' : log 2 ≤ log (2 / ℓ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hl).mpr (by linarith))
  linarith [log_two_gt_d9, mul_nonneg hβ hz.le, one_half_lt_eulerMascheroniConstant]

lemma bandRate_upper {ℓ : ℝ} (hl : 0 < ℓ) (hl' : ℓ ≤ 1) :
    bandRate K ℓ ≤ log (rootDiscr K) / 2 + 100 * log (2 / ℓ) := by
  unfold bandRate
  linarith [bandArch_upper (beta_nonneg K) (beta_le_one K) hl hl']

private noncomputable def betaCoeff (z : ℝ) : ℝ := log (cosh z) * (cosh z / sinh z) - z

private lemma betaCoeff_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt betaCoeff (-log (cosh z) / sinh z ^ 2) z := by
  have hs := sinh_pos_iff.mpr hz
  have hc := cosh_pos z
  have h := hasDerivAt_cosh z
  convert! ((h.log hc.ne').mul (h.div (hasDerivAt_sinh z) hs.ne')).sub (hasDerivAt_id' z) using 1
  simp only [Pi.div_apply]
  field_simp
  linear_combination log (cosh z) * (cosh_sq_sub_sinh_sq z)

private lemma betaCoeff_inj : Set.InjOn betaCoeff (Set.Ioi 0) := by
  refine (strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (betaCoeff_deriv hx).continuousAt.continuousWithinAt) ?_).injOn
  intro x hx'
  have hx : 0 < x := interior_subset hx'
  rw [(betaCoeff_deriv hx).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (log_pos (one_lt_cosh.mpr hx.ne')))
    (pow_pos (sinh_pos_iff.mpr hx) _)

private lemma root_pos : 0 < rootDiscr K := by
  rw [rootDiscr_def]
  have := discr_ne_zero K
  positivity

/-- Two rates at distinct lengths determine beta and root discriminant. -/
theorem invariants_of_bandRate_eq {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (hne : ℓ ≠ ℓ')
    (h : bandRate K ℓ = bandRate L ℓ) (h' : bandRate K ℓ' = bandRate L ℓ') :
    beta K = beta L ∧ rootDiscr K = rootDiscr L := by
  have hβ : beta K = beta L := by
    have hc : betaCoeff (ℓ / 2) ≠ betaCoeff (ℓ' / 2) := fun he =>
      hne (by linarith [betaCoeff_inj (half_pos hℓ) (half_pos hℓ') he])
    apply mul_right_cancel₀ (sub_ne_zero.mpr hc)
    unfold betaCoeff
    dsimp only [bandRate, bandArch] at h h'
    linear_combination 2 * h - 2 * h'
  rw [bandRate, bandRate, hβ] at h
  exact ⟨hβ, log_injOn_pos (root_pos K) (root_pos L) (by linarith)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
