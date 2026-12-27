module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Strip

/-!
# Law on long intervals
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
variable {x : ℝ → E} {z : Ω → E} {φ : E → ℝ}

lemma Reads.test_left (h : Reads x z) (k : Continuous φ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => φ (x t)) volume a b := by
  obtain ⟨C,hC⟩ := h.bdd b
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) C).exists_bound_of_continuousOn k.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrable_const D).mono' (k.measurable.comp h.left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply hD
  simpa using hC t ⟨ha.trans ht.1.le, ht.2⟩

/-- Convergence including all moments, uniformly in the starting point. -/
theorem Reads.samples (h : Reads x z) : Samples x z := by
  refine ⟨h.left, h.right, ?_⟩
  intro φ hc hg
  have k : Probe φ := ⟨hc,hg⟩
  have iz := h.toReadsAt.integrable k
  refine ⟨fun _ _ => h.test_left hc, iz, fun ε hε => ?_⟩
  have hd : 0 < ε/4 := by positivity
  obtain ⟨g,kg,hz,hx⟩ := h.toReadsAt.test k hd
  have zc := hz.bound
  rw [integral_sub iz (integrable_phase kg), Real.norm_eq_abs] at zc
  have ic : Continuous (fun t => g (phase t)) := kg.comp continuous_phase
  have hi (b : ℝ) (hb : 1 ≤ b) : Integrable (fun t => φ (x t) - g (phase t)) (strip 1 b) :=
    (strip_integrable hb).mp ((h.test_left hc le_rfl hb).sub (ic.intervalIntegrable ..))
  filter_upwards [pays_late hi hx hd, phase_law kg hd, eventually_gt_atTop 0]
    with L xe ge hl a ha
  have xc := (xe a ha).bound
  have hb : a ≤ a + L := by linarith
  rw [← strip_integral hb, intervalIntegral.integral_sub (h.test_left hc ha hb)
    (ic.intervalIntegrable ..), Real.norm_eq_abs] at xc
  rw [div_sub' hl.ne', abs_div, abs_of_pos hl, div_lt_iff₀ hl]
  obtain ⟨zc,zc'⟩ := abs_le.mp zc
  obtain ⟨xc,xc'⟩ := abs_le.mp xc
  obtain ⟨gc,gc'⟩ := abs_lt.mp (ge a)
  apply abs_lt.mpr
  constructor
  · linarith only [xc,gc,mul_le_mul_of_nonneg_left zc' hl.le]
  · linarith only [xc',gc',mul_le_mul_of_nonneg_left zc hl.le]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
