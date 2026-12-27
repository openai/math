module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

/-!
# A criterion for normalization
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential

open MeasureTheory Filter Metric Asymptotics _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

/-- Absolute area bounds imply normalization. -/
lemma Normalized.area_control {f : ℂ → ℝ} {a : ℂ → ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume)
    (ha : ∀ z, ‖f z‖ₑ ≤ a z)
    {q : Growth} (hg : ∀ᶠ R in atTop, ∫⁻ z in closedBall 0 R, a z ≤ ENNReal.ofReal (q R))
    {K d : ℝ} (hd : 0 < d)
    (hc : ∀ᶠ R : ℝ in atTop, ∫⁻ z in closedBall (R : ℂ) (R/d), a z ≤ ENNReal.ofReal K) :
    Normalized f := by
  have lf : LocallyIntegrable f := by
    intro z
    obtain ⟨R,hg,hR⟩ := (hg.and (eventually_gt_atTop (dist z 0))).exists
    exact ⟨_, closedBall_mem_nhds_of_mem (mem_ball.mpr hR),
      hf.restrict, ((lintegral_mono ha).trans hg).trans_lt ENNReal.ofReal_lt_top⟩
  have he {x : ℂ} {r M : ℝ} (hM : 0 ≤ M)
      (h : ∫⁻ z in closedBall x r, a z ≤ ENNReal.ofReal M) :
      ‖∫ z in closedBall x r, |f z|‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_le_ofReal_iff hM,
      ofReal_integral_eq_lintegral_ofReal
        (lf.integrableOn_isCompact (isCompact_closedBall ..)).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
    simpa [← Real.norm_eq_abs, ofReal_norm] using (lintegral_mono ha).trans h
  obtain ⟨n, hn⟩ := q.power
  refine ⟨lf, ⟨n, .of_bound (2^n) ?_⟩, 1/d, by positivity, ?_⟩
  · filter_upwards [hg, eventually_ge_atTop 2] with R hg hR
    refine ((he (q.nonneg _) hg).trans (hn _ (by linarith))).trans ?_
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by rw [Real.norm_eq_abs]; linarith [le_abs_self R]) _
  · have h : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun R ↦ R^2 :=
      isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop (by decide))))
    refine IsBigO.trans_isLittleO (.of_bound |K| ?_) h
    filter_upwards [hc] with R hc
    rw [show 1/d*R = R/d by ring, norm_one, mul_one]
    exact he (abs_nonneg _) (hc.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))

/-- When the function is itself the real part of the upper bound. -/
lemma enorm_ennreal_toReal_le (a : ℝ≥0∞) : ‖a.toReal‖ₑ ≤ a := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential
