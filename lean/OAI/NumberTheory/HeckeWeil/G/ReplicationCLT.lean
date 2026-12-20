module
public import OAI.NumberTheory.HeckeWeil.G.Cylinder
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw
public import OAI.NumberTheory.HeckeWeil.G.Scaled

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter Web MeasureTheory ProbabilityTheory Topology
open scoped Real

variable {F : Frame} {W : Web F} [Lat W] {A : F} {x : W A}

lemma displ_prob [DisplAPI.{1}] (x y : W A) : IsProbabilityMeasure (displ x y) :=
  ⟨by simpa [Lat.rate_one] using congrArg ENNReal.ofReal (displ_mass x y)⟩

attribute [local instance] displ_prob

lemma displ_scalePt [StrikeAPI] [DisplAPI.{1}] (c : ℝ) (x : W A) :
    displ 0 (scalePt c x) = (displ 0 x).map (Rescale.factor c * ·) := by
  apply displ_unique
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (displ_int ..).const_mul _
  · intro t
    rw [strike_scale (Rescale.factor_pos _), displ_call]
    exact Rescale.call_eq (rescale c (0 : W A)) (rescale c x) _

variable [Conic W] [AllTight W] [TrivialCenter W]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma charFun_powPt (x : W A) (n : ℕ) (t : ℝ) :
    charFun (displ 0 (powPt x n)) t = charFun (displ 0 x) t ^ n := by
  induction n with
  | zero => simp [displ_self, Lat.rate_one]
  | succ n ih =>
    rw [powPt_succ, displ_ten, charFun_conv, ih, pow_succ']

/-- Call convergence at CLT scale, allowing a fixed factor c in the scale. -/
lemma Center.call_clt (hx : Center x) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun n : ℕ => call 0 (scalePt (c * (√n)⁻¹) (powPt x n)) s) atTop
      (𝓝 (strike (gauss (c * size x)) s)) := by
  simp_rw [← displ_call]
  apply tendsto_strike_gauss (C := (c * size x) ^ 2) _ (fun _ => displ_sq ..)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [tight_iff_second.mp (bt_tight _), Scaled.size_eq, val_scalePt, hx.size_pow,
      Rescale.factor_eq (by positivity), mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  · intro t
    simp_rw [displ_scalePt, charFun_map_mul, charFun_powPt]
    rcases (size_nonneg x).eq_or_lt with hx0 | hx0
    · rw [size_eq_zero.mp hx0.symm]
      simp [displ_self, Lat.rate_one, gauss_zero]
    rw [← gauss_scale, charFun_map_mul]
    apply (clt_pow_pos _
      (by rw [displ_mean, hx.len_zero, AR.len_zero, sub_zero]) hx0
      (tight_iff_second.mp (bt_tight x)) (c * t)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Rescale.factor_eq (by positivity), mul_assoc, mul_left_comm c]

end OAI.NumberTheory.HeckeWeil.G
