module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec

import OAI.LieTheory.Langlands.Local
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.Distribution

/-!
# Price formula in terms of the Lie wave
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open LieTheory.Langlands

open scoped ContDiff
open TimeGroup

set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]
  (f : Profile Gal(K/ℚ))

lemma compactLie : IsCompactLie Gal(K/ℚ) :=
  IsLie.isCompactLie _

lemma signal_test (hf : ∀ g, ContDiff ℝ ∞ (fun t : ℝ => f (Multiplicative.ofAdd t, g))) :
    IsGroupTest (⇑f.signal) := by
  let := compactLie K
  refine ⟨isC_iff_isCAt.mpr fun x => ?_, f.signal.hasCompactSupport⟩
  have hc : ContDiff ℝ ∞ (fun t : ℝ => f.signal (Multiplicative.ofAdd t, x.2)) := by
    simp only [Profile.signal_apply]
    exact (contDiff_id.div_const 2).exp.mul (hf _)
  refine ((smooth_time.postcomp hc).isCAt x).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto x).eventually
    (show ∀ᶠ z in nhds x.2, z = x.2 by simp [nhds_discrete])] with y e
  rw [← e]
  rfl

lemma corr_test (hf : ∀ g, ContDiff ℝ ∞ (fun t : ℝ => f (Multiplicative.ofAdd t, g))) :
    IsGroupTest (fun z => (corr f.signal f.signal z : ℂ)) := by
  let := compactLie K
  have h := signal_test K f hf
  exact (h.corr h).ofReal

lemma poleCost_signal : poleCost f.signal = f.mass * f.moment := by
  unfold poleCost Profile.mass Profile.moment
  refine congrArg₂ _ (MeasureTheory.integral_congr_ae (.of_forall fun z => ?_))
    (MeasureTheory.integral_congr_ae (.of_forall fun z => ?_))
  · dsimp only
    rw [Profile.signal_apply, mul_right_comm, ← Real.exp_add, neg_div, add_neg_cancel,
      Real.exp_zero, one_mul]
  · dsimp only
    rw [Profile.signal_apply, mul_right_comm, ← Real.exp_add, add_halves]

/-- Smooth pricing identity on profiles for the field, via its Lie wave. -/
theorem price_wave [IsGalois ℚ K] [WaveTheory.{0}]
    (hs : IsSpectrum (ramPrimes K) (frobLaw K))
    (hf : ∀ g, ContDiff ℝ ∞ (fun t : ℝ => f (Multiplicative.ofAdd t, g))) (w : ℝ) :
    let W := lieWave (ramPrimes K) (frobLaw K)
    IsLieWave (ramPrimes K) (frobLaw K) W ∧
      price K w f = (↑(w * f.moment - W.Lreal (corr f.signal f.signal) / 2 : ℝ) : EReal) := by
  let := compactLie K
  intro W
  have h : IsLieWave _ _ W := hs.isLieWave
  refine ⟨h, ?_⟩
  have test := signal_test K f hf
  have e : (energy K f.signal : EReal) = ↑(energy K f.signal).toReal :=
    (EReal.coe_ennreal_toReal (h.cost.finite test)).symm
  have g : (energy K f.signal).toReal = _ := h.cost.eq test
  rw [price, e, g, poleCost_signal, ← EReal.coe_add]
  congr 1
  ring

lemma integrable_auto (z : TimeGroup Gal(K/ℚ)) :
    MeasureTheory.Integrable (fun x => f.signal x * f.signal (x * z)) (kappa _) := by
  simp_rw [mul_comm (f.signal _) (f.signal (_ * _))]
  obtain ⟨_, h⟩ := f.signal.bdd
  exact f.signal.integrable.bdd_mul
    (f.signal.measurable.comp (measurable_id.mul_const z)).aestronglyMeasurable
      (.of_forall fun _ => h _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
