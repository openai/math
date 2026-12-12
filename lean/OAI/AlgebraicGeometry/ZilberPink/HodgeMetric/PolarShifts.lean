module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SmoothSample
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

omit [DecidableEq n] in
lemma volume_pos (Q : Mat n) : 0 < (volumeUnit Q).val := by
  unfold volumeUnit
  split
  · exact zero_lt_one
  · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm ‹‖Q‖ ≠ 0›)

lemma normedPair_anti (R : Pairing n) (w : ℤ) (F : Filtration n)
    (a : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal R w F) : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal (normedPair R) w F := by
  let c := ((volumeUnit R.Q)⁻¹).val
  have cp : 0 < c := by simpa [c] using volume_pos R.Q
  have nh (u v) : (normedPair R).h u v = c • (R.h u v) := by
    change star u ⬝ᵥ (c • R.Q) *ᵥ v = c • (star u ⬝ᵥ R.Q *ᵥ v)
    rw [smul_mulVec, dotProduct_smul]
  have nz (u v) : (normedPair R).h u v = 0 ↔ R.h u v = 0 := by
    rw [nh, smul_eq_zero_iff_right cp.ne']
  refine ⟨⟨a.1.anti, a.1.top, a.1.bot, ?_⟩, ?_⟩
  · intro p v hv hne e
    have h := a.1.pos p v hv hne (fun u hu => (nz _ _).mp (e u hu))
    change 0 < _ * ((normedPair R).h v v).re
    rw [nh, Complex.real_smul, Complex.re_ofReal_mul, mul_left_comm]
    exact mul_pos cp h
  · simpa only [nz] using a.2

lemma normedPair_norm [Nonempty n] (R : Pairing n) : ‖(normedPair R).Q‖ = 1 := by
  have h : ‖R.Q‖ ≠ 0 := norm_ne_zero_iff.mpr R.isUnit.ne_zero
  unfold normedPair volumeUnit
  simp [h, norm_smul]

lemma normedPair_isom (R : Pairing n) {g : Mat n} (h : R.Isom g) :
    (normedPair R).Isom g := by
  change gᴴ * (_ • R.Q) * g = (_ : ℝ) • R.Q
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

namespace PeriodVariation.Good

variable {V : PeriodVariation B n} (h : V.Good)
include h

theorem vine_anti (x) : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal V.vine.pair V.w (V.vine.F x) :=
  normedPair_anti _ _ _ (h.anti x)

theorem vine_sign : V.vine.pair.Qᵀ = ((-1 : ℂ)^V.w) • V.vine.pair.Q := by
  unfold vine normedPair
  simp only [transpose_smul, h.sign]
  rw [smul_comm]

theorem flag_step (x y e) :
    V.F y = FlagInterpolation.push ((V.shift x y e).val.map (algebraMap ℚ ℂ)) (V.F x) := by
  unfold F
  rw [h.P_eq x y e, ← e, ← FlagInterpolation.push_mul]
  rfl

theorem isom (x y e) :
    V.pairing.Isom ((V.shift x y e).val.map (algebraMap ℚ ℂ)) := by
  obtain ⟨a,ha⟩ := h.pol
  let g := (V.shift x y e).val.map (algebraMap ℚ ℂ)
  change gᴴ * V.pairing.Q * g = V.pairing.Q
  have he : (V.P y).val = g * (V.P x).val := by
    rw [h.P_eq x y e]; rfl
  have ht : gᴴ = gᵀ := by ext; simp [g]
  apply (V.P x).isUnit.mul_right_cancel
  apply ((isUnit_transpose _).mpr (V.P x).isUnit).mul_left_cancel
  rw [← Matrix.mul_assoc _ V.pairing.Q, ht, ha, e, ← ha, he, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem horizontal (f : ℂ → B.U.Mark) (z : ℂ) (hc : ContinuousAt f z)
    (hf : ∀ a, AnalyticAt ℂ (fun w => B.U.loc (f w) a) z) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.F ∘ f) z := by
  let g : Plot B.U := {
    pt := f ∘ (· + z)
    cont := ContinuousAt.comp (by simpa using hc) (continuousAt_id.add continuousAt_const)
    hol a := (show AnalyticAt ℂ (fun w => B.U.loc (f w) a) (0 + z) from by
      simpa using hf a).comp (f := (· + z)) (analyticAt_id.add analyticAt_const)
  }
  have hh : OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.F ∘ g.pt) (z-z) := by simpa using h.griff g
  simpa [g,Function.comp_def] using hh.comp (φ := (· - z)) (analyticAt_id.sub analyticAt_const)

theorem vine_good {G : VariationBase B} (g : G.Generates V.toArithmeticSystem) : V.vine.Good G where
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  isom x y e := normedPair_isom _ (h.isom x y e)
  flag := h.flag_step
  positive x := (h.vine_anti x).1
  horizontal := h.horizontal
  generates := g

end PeriodVariation.Good

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
