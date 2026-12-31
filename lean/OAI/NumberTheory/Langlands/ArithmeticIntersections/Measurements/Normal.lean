module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Natural
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire.Duration
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Scaling of distances between Gaussian charges
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory MeasureTheory
open scoped NNReal

theorem gaussian_mean {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : Score2 L) {r : ℝ} {v : ℝ≥0}
    (h : x.law = ENNReal.ofReal r • gaussianReal 0 v) :
    x.mean = 0 := by
  rw [Score.mean, h, integral_smul_measure, integral_id_gaussianReal, smul_zero]

theorem gaussian_pair {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : Score2 L) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (h : x.law = ENNReal.ofReal r • gaussianReal 0 v.toNNReal) :
    x.pair x = r * v := by
  rw [Score.pair_self_eq_integral, h, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hr]
  have e := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal,
    Real.coe_toNNReal _ hv] at e
  simp only [sub_zero] at e
  rw [e]

namespace Assignment

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K] {F : Frame c K}
  {x y : Assignment F} {v w : ℝ}

omit [TensorMeasured K] in
theorem d_sq_ip (x y : Assignment F) :
    x.d y ^ 2 = x.ip x + y.ip y - 2 * x.ip y := by
  rw [d, div_pow, Real.sq_sqrt (Real.log_pos (by norm_num : (1:ℝ)<2)).le, Score2.dist_sq_pair]
  unfold ip
  ring

namespace Gaussian

variable (hx : x.Gaussian v) (hy : y.Gaussian w)
include hx

theorem mean_flag (X : PureWire c) : (x.flag X).mean = 0 := gaussian_mean _ (hx.law X)

theorem pair_diag (X : PureWire c) :
    (x.flag X).pair (x.flag X) = X.mass * X.duration * v := by
  rw [mul_assoc]
  exact gaussian_pair _ X.mass_nonneg (mul_nonneg X.duration_nonneg hx.nonneg) (hx.law X)

theorem ip_diag : x.ip x = v := by
  rw [ip, hx.pair_diag, Clock.mass_bit, Clock.duration_bit, one_mul]
  exact mul_div_cancel_left₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem regular : x.Regular := by
  refine ⟨hx.tensor, fun e => hx.toCharge.iso e, fun X hd => ?_⟩
  rw [← dist_eq_zero, ← sq_eq_zero_iff, ← pairing_self, Score2.pairing_eq, hx.pair_diag, hd,
    mul_zero, zero_mul]

include hy

theorem distance (h : F.Valid) (X : PureWire c) :
    dist (x.flag X) (y.flag X) ^ 2 = X.mass * X.duration * (x.d y) ^ 2 := by
  rcases X.mass_nonneg.eq_or_lt with z|hp
  · rw [h.flag_unique z.symm (x.flag X) (y.flag X), dist_self, ← z]
    ring
  have ht : PureWire.IsTime (fun T => dist (x.flag T) (y.flag T) ^ 2 / T.mass) := by
    refine ⟨fun T hm => div_nonneg (sq_nonneg _) hm.le, ?_, ?_⟩
    · intro S T e _
      obtain ⟨f⟩ := h.exists_iso e
      rw [← hx.regular.iso f, ← hy.regular.iso f, dist_carry, e.mass]
    · intro S T hs ht
      rw [hx.tensor, hy.tensor, h.dist_sq_pack, PureWire.mass_tensor,
        hx.mean_flag, hy.mean_flag]
      field_simp
      ring
  have e := (div_eq_iff hp.ne').mp (ht.eq_duration hp)
  rw [e, Clock.mass_bit, d, div_pow, Real.sq_sqrt (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  ring

theorem pair_flag (h : F.Valid) (X : PureWire c) :
    (x.flag X).pair (y.flag X) = X.mass * X.duration * x.ip y := by
  have e := hx.distance hy h X
  rw [Score2.dist_sq_pair, hx.pair_diag, hy.pair_diag, d_sq_ip, hx.ip_diag, hy.ip_diag] at e
  linear_combination -e / 2

theorem ext_of_d (h : F.Valid) (e : x.d y = 0) : x = y := by
  apply Assignment.ext
  intro X
  rw [← dist_eq_zero, ← sq_eq_zero_iff, hx.distance hy h, e]
  ring

end Gaussian
end Assignment
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
