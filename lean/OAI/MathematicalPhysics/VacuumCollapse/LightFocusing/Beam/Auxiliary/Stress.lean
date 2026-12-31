module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Studio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Momentum integral -/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open MeasureTheory SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

public lemma integrable_stress (a : Auxiliary Y) (z : V 4) :
    Integrable (fun p => (a.f z p / (√(-(a.G z).det) * (-aff (a.G z) p))) •
      Matrix.vecMulVec (wav (a.G z) p) (wav (a.G z) p)) := by
  obtain ⟨b, B, hb, s⟩ := a.band
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 B)
      (fun p hp => mem_closedBall_zero_iff.mpr
        (s z p (fun h => hp (by simp only [h, zero_div, zero_smul]))).2))
  intro p
  by_cases hn : p = 0
  · refine (continuousAt_const (y := (0 : Mat 4 4))).congr ?_
    filter_upwards [continuousAt_id.norm.eventually
      (gt_mem_nhds (show ‖p‖ < b by simpa [hn]))] with q hq
    rw [show a.f z q = 0 from by_contradiction fun h => (s z q h).1.not_gt hq, zero_div, zero_smul]
  have g := a.sliced z
  have u := (continuousAt_const (y := a.G z)).prodMk (continuousAt_id (x := p))
  have v := (cd_wav (n := 0) g hn).continuousAt.comp u
  simp only [div_mul_eq_div_div]
  have fc : Continuous (a.f z) := a.f_cd.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((fc.continuousAt.div_const _).div ((cd_aff (n := 0) g hn).continuousAt.comp u).neg
    (neg_pos.mpr (aff_neg g hn)).ne').smul (v.matrix_vecMulVec v)

open Reduction SmoothBranching.Stat.Rf SmoothBranching.CEFE SmoothBranching.CEFE.Wave

public lemma price_eq (a : Auxiliary Y) (t x k) :
    a.price true t (x, k) =
      (2 * Real.pi)^3 * (a.f (tx t x) k /
        (√(-(a.G (tx t x)).det) * (-aff (a.G (tx t x)) k))) := by
  rw [show a.G (tx t x) = F.metric (a.e (tx t x)) from (a.metric _).symm,
    F.Studio.sqrt_det (a.e_pos _)]
  simp [price, phaseSign, flux, ← mul_div_assoc]
  rw [neg_div, div_neg]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary
