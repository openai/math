module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Cloud

/-!
# Monotone convergence for bounded expectations
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

public theorem integrable_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℝ}
    (f : ℕ → X → ℝ) (hn : ∀ n x, 0 ≤ f n x) (hm : Monotone f)
    (hi : ∀ n, Integrable (f n) μ) (hb : ∀ n, ∫ x, f n x ∂μ ≤ B) :
    ∃ F, Integrable F μ ∧ (∫ x, F x ∂μ) ≤ B ∧ ∀ᵐ x ∂μ, ∀ n, f n x ≤ F x := by
  let g (n : ℕ) x := ENNReal.ofReal (f n x)
  let G x := ⨆ n, g n x
  have hg n : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hG : AEMeasurable G μ := AEMeasurable.iSup hg
  have h : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup' hg (by
      filter_upwards with x i j h using ENNReal.ofReal_le_ofReal (hm h x))]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have h' := (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨_, integrable_toReal_of_lintegral_ne_top hG h', ?_, ?_⟩
  · rw [integral_toReal hG (ae_lt_top' hG h')]
    exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg (hn 0)).trans (hb 0)) h
  · filter_upwards [ae_lt_top' hG h'] with x hx n
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (le_iSup (fun j => g j x) n)

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
