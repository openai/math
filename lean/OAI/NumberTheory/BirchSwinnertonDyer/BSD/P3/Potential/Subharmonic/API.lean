module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Riesz


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


namespace Subharmonic

variable {f : ℂ → EReal} {z : ℂ} {r : ℝ}

theorem leMean_area (hf : Subharmonic f) (hz : f z ≠ ⊥) (hr : 0 < r) :
    LeMean (f z).toReal f (area z r) := by
  exact Impl.leMean_area hf hz hr

/-- Area submean inequality after holomorphic substitution. -/
theorem leMean_area_comp (hf : Subharmonic f) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall z r))
    (hz : f (g z) ≠ ⊥) (hr : 0 < r) :
    LeMean (f (g z)).toReal (f ∘ g) (area z r) := by
  exact Impl.leMean_area_comp hf hg hz hr

/-- Approximate continuity. -/
theorem tendsto_ap (hf : Subharmonic f) (z : ℂ) :
    Tendsto f (ap z) (𝓝 (f z)) := by
  exact Impl.tendsto_ap hf z

theorem tendsto_toReal_ap (hf : Subharmonic f) (hz : f z ≠ ⊥) :
    Tendsto (fun w ↦ (f w).toReal) (ap z) (𝓝 (f z).toReal) :=
  (EReal.tendsto_toReal (hf.ne_top z) hz).comp (hf.tendsto_ap z)

theorem ae_ne_bot (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    ∀ᵐ z, f z ≠ ⊥ := by
  exact Impl.ae_ne_bot hf h

theorem hasCurvature (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    HasCurvature (fun z ↦ (f z).toReal) (.ofMeasure (riesz f)) := by
  exact Impl.hasCurvature hf h

theorem locallyIntegrable (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    LocallyIntegrable fun z ↦ (f z).toReal := by
  rw [← locallyIntegrableOn_univ]
  exact (hf.hasCurvature h).locallyIntegrable

theorem isLocallyFiniteMeasure (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) :
    IsLocallyFiniteMeasure (riesz f) := by
  constructor
  exact fun z ↦ ⟨_, closedBall_mem_nhds z zero_lt_one,
    (hf.hasCurvature h).finite.pos (isCompact_closedBall ..) (subset_univ _)⟩

theorem riesz_closedBall_lt_top (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) (z : ℂ) (r : ℝ) :
    riesz f (closedBall z r) < ∞ := by
  have := hf.isLocallyFiniteMeasure h
  exact measure_closedBall_lt_top

/-- Jensen increments: bounds on a secant slope. -/
theorem increment_bounds (hf : Subharmonic f) (hz : f z ≠ ⊥)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (riesz f).real (closedBall z r) * log (R / r) ≤ increment f z R - increment f z r ∧
    increment f z R - increment f z r ≤ (riesz f).real (closedBall z R) * log (R / r) := by
  exact Impl.increment_bounds hf hz hr hR

theorem continuousAt_increment (hf : Subharmonic f) (hz : f z ≠ ⊥) (hr : 0 < r) :
    ContinuousAt (increment f z) r := by
  exact Impl.continuousAt_increment hf hz hr

end Subharmonic

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
