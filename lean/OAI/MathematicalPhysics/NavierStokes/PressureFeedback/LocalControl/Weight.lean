module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Plant
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A causal average of transferred coefficients

This is the real low-pass operator used in the pressure response.
In particular, see `weight_normalized` and `lp_causal` for the interpretation.
Only an earlier window of length the gap can contribute; the kernel
is a positive average throughout observation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField _root_.MeasureTheory Set
open scoped FastVector FastRealJet

namespace Index

open Real

private theorem kernel_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (deriv smoothTransition) :=
  ContDiff.deriv' (smoothTransition.contDiff (n := ⊤))

private theorem live {x} (h : deriv smoothTransition x ≠ 0) : x ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · by_contra! hx
    exact h (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y =>
      le_trans (smoothTransition.zero_of_nonpos hx).le (smoothTransition.nonneg y)))
  · by_contra! hx
    exact h (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y =>
      le_trans (smoothTransition.le_one y) (smoothTransition.one_of_one_le hx).ge))

variable [p : Params] (u : Index)

theorem weight_nonneg (t s) : 0 ≤ u.weight t s :=
  div_nonneg smoothTransition.monotone.deriv_nonneg u.gap_pos.le

theorem weight_lag {t s} (h : u.weight t s ≠ 0) : t - s ∈ Ioo u.gap (2 * u.gap) := by
  unfold weight at h
  have hz := live (div_ne_zero_iff.mp h).1
  rw [mem_Ioo, sub_pos, lt_div_iff₀ u.gap_pos, sub_lt_iff_lt_add,
    div_lt_iff₀ u.gap_pos, one_mul, one_add_one_eq_two] at hz
  exact hz

theorem weight_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u.weight) :=
  (kernel_smooth.comp (((contDiff_fst.sub contDiff_snd).div_const _).sub contDiff_const)).div_const _

theorem weight_continuous (t) : Continuous (u.weight t) :=
  u.weight_smooth.continuous.uncurry_left t

private theorem antideriv (t s) : HasDerivAt
    (fun r => -smoothTransition ((t - r) / u.gap - 1)) (u.weight t s) s := by
  have d := (((hasDerivAt_id' s).const_sub t).div_const u.gap).sub_const 1
  convert (((smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    _).hasDerivAt.comp s d).neg using 1 <;> try rfl
  unfold weight
  ring

/-- Kernel normalization on intervals containing the window. -/
theorem integral_weight {a b t} (ha : a ≤ t - 2 * u.gap) (hb : t - u.gap ≤ b) :
    ∫ s in a..b, u.weight t s = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => u.antideriv t s)
    ((u.weight_continuous t).intervalIntegrable ..)]
  rw [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ u.gap_pos]; linarith
  · rw [sub_nonpos, div_le_iff₀ u.gap_pos]; linarith

theorem weight_normalized {t} (ht : t ∈ Icc 1 u.E) :
    ∫ s in u.start..u.E, u.weight t s = 1 := by
  apply u.integral_weight _ ((sub_le_self _ u.gap_pos.le).trans ht.2)
  have g : u.gap ≤ (2 : ℝ) ^ (-2 : ℝ) := calc
    _ ≤ u.T ^ (-2 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by linarith [u.two]) (by
        rw [neg_le_neg_iff]
        unfold Params.B Params.K
        exact_mod_cast Nat.le_add_left ..)
    _ ≤ _ := rpow_le_rpow_of_nonpos (by norm_num) u.two (by norm_num)
  norm_num at g
  unfold start
  linarith [ht.1, inv_pos.mpr (u.e_pos 208)]

theorem weight_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Index) t,
    (∀ s, ‖u.weight t s‖ ≤ C / u.gap) ∧
    ∀ r s, ‖u.weight t r - u.weight t s‖ ≤ (C / u.gap ^ 2) * |r - s| := by
  have hc : HasCompactSupport (deriv smoothTransition) :=
    .of_support_subset_isCompact isCompact_Icc
      (fun _ hx => Ioo_subset_Icc_self (live hx))
  obtain ⟨S, hS⟩ := hc.exists_bound_of_continuous kernel_smooth.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc kernel_smooth (by simp)
  refine ⟨max S L, le_max_of_le_right L.coe_nonneg, fun u t => ?_⟩
  have hg := u.gap_pos
  constructor
  · intro s
    rw [weight, norm_div, Real.norm_of_nonneg hg.le]
    exact div_le_div_of_nonneg_right ((hS _).trans (le_max_left ..)) hg.le
  · intro r s
    rw [weight, weight, ← sub_div, norm_div, Real.norm_of_nonneg hg.le, ← dist_eq_norm_sub]
    apply le_trans (div_le_div_of_nonneg_right (hL.dist_le_mul ..) hg.le)
    rw [dist_sub_right, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div,
      abs_of_pos hg, abs_sub_comm]
    calc
      _ ≤ (max S L * (|r - s| / u.gap)) / u.gap := by gcongr; exact le_max_right ..
      _ = _ := by ring

theorem integral_weight_continuous {g : ℝ → Port} {a b : ℝ}
    (h : IntervalIntegrable g volume a b) :
    Continuous (fun t => ∫ s in a..b, u.weight t s • g s) := by
  obtain ⟨C, _, hc⟩ := weight_bounds (p := p)
  apply intervalIntegral.continuous_of_dominated_interval _ _
    (h.norm.const_mul (C / u.gap))
  · filter_upwards with s _
    exact (u.weight_smooth.continuous.uncurry_right s).smul continuous_const
  · exact fun t => (intervalIntegrable_iff.mp
      (h.continuousOn_smul (u.weight_continuous t).continuousOn)).aestronglyMeasurable
  · intro t
    filter_upwards with s _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hc u t).1 s) (norm_nonneg _)

/-- Regular-to-regular transfer in `Rig.direct` (`Harmonic.SolidHarmonic.VJet.down` at normalized pole). -/
def send (t : ℝ) : Port →L[ℝ] Port :=
  (u.n⁻¹ • VJet.scale u.n⁻¹).comp (VJet.translate (u.Rc⁻¹ • u.pole t))

theorem send_continuous [VJet.Translation] : Continuous u.send := by
  have hc : Continuous u.pole := by unfold pole; fun_prop
  exact continuous_const.clm_comp ((VJet.contDiff_translate _).continuous.comp
    (hc.const_smul u.Rc⁻¹))

end Index

namespace Rig

variable [Params] {u : Index} (R : Rig u) {g g' : ℝ → Ports₂} {t : ℝ}

theorem direct_eq (g t) : R.direct g t = u.send t (g t).1 := rfl

/-- Causality without any regularity assumption. -/
theorem lp_causal (h : ∀ s ∈ Icc u.start t, (g s).1 = (g' s).1) :
    R.lp g t = R.lp g' t := by
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  by_cases hz : u.weight t s = 0
  · rw [hz, zero_smul, zero_smul]
  rw [uIcc_of_le (u.start_lt.trans u.one_lt_E).le] at hs
  have d := (u.weight_lag hz).1
  rw [R.direct_eq, R.direct_eq, h s ⟨hs.1, by linarith [u.gap_pos]⟩]

variable [VJet.Translation]

theorem direct_continuous (h : Continuous g) : Continuous (R.direct g) :=
  u.send_continuous.clm_apply h.fst

theorem lp_continuous (h : Continuous g) : Continuous (R.lp g) :=
  u.integral_weight_continuous ((R.direct_continuous h).intervalIntegrable ..)

variable {R}

theorem Inputs.direct_integrable (h : R.Inputs g) (s t : ℝ) :
    IntervalIntegrable (R.direct g) volume s t := by
  have d := u.send_continuous.norm.mul continuous_const (g := fun _ => u.F ^ (0.65 : ℝ))
  apply (d.intervalIntegrable s t).mono_fun'
  · exact ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (u.send_continuous.aestronglyMeasurable.prodMk h.measurable.fst)).restrict
  · exact Filter.Eventually.of_forall fun x => ((u.send x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (h.bound x)) (norm_nonneg _))

theorem Inputs.lp_continuous (h : R.Inputs g) : Continuous (R.lp g) :=
  u.integral_weight_continuous (h.direct_integrable ..)

end Rig
end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
