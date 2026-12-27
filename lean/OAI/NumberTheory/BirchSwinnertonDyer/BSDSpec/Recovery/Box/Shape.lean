module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.ChoirBlur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.API
import Mathlib.Analysis.Calculus.ParametricIntegral


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set MeasureTheory Filter Sonar.Blur Fan
open Complex (I)

def layers (b h : ℝ) : ℕ := max 1 ⌊b * h / 128⌋₊

theorem layers_pos (b h : ℝ) : 0 < layers b h :=
  le_max_left 1 _

theorem layers_le {b h : ℝ} (h₀ : 128 ≤ b * h) : layers b h ≤ b * h / 128 := by
  unfold layers
  push_cast
  exact max_le (by linarith) (Nat.floor_le (by linarith))

theorem le_layers (b h : ℝ) : b * h / 128 - 1 ≤ layers b h := by
  unfold layers
  push_cast
  exact le_max_of_le_right (Nat.sub_one_lt_floor _).le

def veil (b h : ℝ) (x : ℝ) : ℂ :=
  spline h (layers b h) x

def pulse (b h : ℝ) (J : ℝ → ℂ) (x : ℝ) : ℂ :=
  veil b h x * J x

structure Click (b : ℝ) (J : ℝ → ℂ) : Prop where
  enhance : ∃ H, Enhance (b / 8) 2 J H
  integrable : Integrable J
  integral : ∫ x, ‖J x‖ ≤ 10 ^ 5 / b

variable {b h : ℝ} {J : ℝ → ℂ}

theorem veil_cont (b h : ℝ) : Continuous (veil b h) :=
  Complex.continuous_ofReal.comp (spline_contDiff (layers_pos ..)).continuous

theorem veil_zero (hh : 0 < h) {x : ℝ} (hx : h < |x|) : veil b h x = 0 := by
  rw [veil, spline_zero hh (layers_pos ..) (by linarith), Complex.ofReal_zero]

theorem veil_cpt (hh : 0 < h) : HasCompactSupport (veil b h) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (show _ ⊆ Icc (-h) h from
    fun _ hx => abs_le.mp (le_of_not_gt fun h => hx (veil_zero hh h)))

theorem veil_le (hh : 0 < h) (x : ℝ) : ‖veil b h x‖ ≤ 1 := by
  have hx := spline_mem hh (layers_pos b h) (x := x)
  rw [veil, Complex.norm_real, Real.norm_of_nonneg hx.1]
  exact hx.2

theorem veil_one (hh : 0 < h) {x : ℝ} (hx : |x| ≤ h / 4) : veil b h x = 1 := by
  rw [veil, spline_one hh (layers_pos ..) hx, Complex.ofReal_one]

theorem Click.cont (hc : Click b J) : Continuous (pulse b h J) :=
  (veil_cont ..).mul hc.enhance.choose_spec.smooth.continuous

theorem pulse_zero (hh : 0 < h) {x : ℝ} (hx : h < |x|) : pulse b h J x = 0 := by
  rw [pulse, veil_zero hh hx, zero_mul]

theorem pulse_cpt (hh : 0 < h) : HasCompactSupport (pulse b h J) :=
  (veil_cpt hh).mul_right

theorem diff_forth {f : ℝ → ℂ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Differentiable ℂ (forth f) := by
  intro z
  let g (w : ℂ) (x : ℝ) := Complex.exp (w*x) * x * f x
  let g' (x : ℝ) := exp ((‖z‖+1)*|x|) * |x| * ‖f x‖
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun w => (forth_int hf hk w).aestronglyMeasurable) (forth_int hf hk z)
    (F' := g) (bound := g') (by unfold g; fun_prop) ?_ ?_ ?_).2.differentiableAt
  · refine ae_of_all _ fun x w hw => ?_
    have h : (w*(x:ℂ)).re ≤ (‖z‖+1)*|x| := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w z]
    unfold g
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    dsimp [g']
    gcongr
  · exact (show Continuous g' by unfold g'; fun_prop).integrable_of_hasCompactSupport
      (hk.norm.mul_left)
  · refine ae_of_all _ fun x w _ => ?_
    simpa using ((hasDerivAt_id' w).mul_const (x:ℂ)).cexp.mul_const (f x)

theorem forth_pulse (hh : 0 < h) {H : FilterOp} (hf : Enhance (b / 8) 2 J H) :
    forth (pulse b h J) = H (forth (veil b h)) :=
  hf.forth_mul (veil_cont ..) (veil_cpt hh)

theorem forth_veil (b : ℝ) (hh : 0 < h) (z : ℂ) :
    forth (veil b h) z =
      let k := layers b h
      h * sinhc ((↑(h/2 : ℝ) : ℂ) * z) * sinhc ((↑(h/(4*k) : ℝ) : ℂ) * z) ^ k :=
  laplace_spline hh (layers_pos ..) z

/-- Main bound, using the integral norm of the modulator. -/
theorem Click.bound (hc : Click b J) (hh : 0 < h) (z : ℂ) :
    ‖forth (pulse b h J) z‖ ≤ exp (h*|z.re|) * (10^5 / b) := by
  refine (norm_integral_le_of_norm_le
    (hc.integrable.norm.const_mul (exp (h*|z.re|))) ?_).trans ?_
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    by_cases hx : |x| ≤ h
    · rw [pulse, norm_mul]
      exact mul_le_mul (norm_exp_le hx _)
        (mul_le_of_le_one_left (norm_nonneg _) (veil_le hh _)) (by positivity) (by positivity)
    · rw [pulse_zero hh (not_le.mp hx), norm_zero, mul_zero]
      positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc.integral (by positivity)

/-- Tail bound, using the limited bandwidth of the modulation. -/
theorem Click.tail (hc : Click b J) (hb : 0 < b) (hh : 0 < h) (hbh : 128 ≤ b*h)
    (z : ℂ) (hz : b / 2 ≤ ‖z‖) :
    ‖forth (pulse b h J) z‖ ≤ 2 * (h * exp (h*|z.re|) * (b / (16*‖z‖))^layers b h) := by
  obtain ⟨H,hf⟩ := hc.enhance
  rw [forth_pulse hh hf]
  apply hf.norm_le (diff_forth (veil_cont ..) (veil_cpt hh)).continuous
  intro v hv
  let w := z + I*v
  have pw : ‖z‖ ≤ 2 * ‖w‖ := by
    have hv' : ‖w-z‖ = |v| := by simp [w]
    linarith [norm_le_norm_sub_add z w, norm_sub_rev z w]
  have zp : 0 < ‖z‖ := by linarith
  have wp : 0 < ‖w‖ := by linarith
  refine (laplace_spline_le hh (layers_pos b h) (norm_pos_iff.mp wp)).trans ?_
  rw [show w.re = z.re by simp [w]]
  have hr : 4 * layers b h / (h * ‖w‖) ≤ b / (16*‖z‖) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    grw [layers_le hbh, pw]
    exact le_of_eq (by ring)
  gcongr

def tone (b : ℝ) (x : ℝ) : ℂ :=
  Real.sinc (b * x / 1000) ^ 24

def cone (b h : ℝ) : ℝ → ℂ :=
  pulse b h (tone b)

theorem tone_click (hb : 0 < b) : Click b (tone b) := by
  have et : tone b = fun s => (Real.sinc ((b/1000) * (s-0)) : ℂ)^24 := by
    funext s
    rw [tone, sub_zero, div_mul_eq_mul_div]
  have en : ∃ H, Enhance (b / 8) 2 (tone b) H := by
    rw [et]
    refine ⟨_, ((enhance (b/1000) 0).iterate 24).mono ?_ (by norm_num)⟩
    rw [abs_of_pos (by positivity)]
    norm_num; linarith
  obtain ⟨hi,hb'⟩ := sinc_l2 (b/1000) (by positivity)
  have le (s : ℝ) : ‖tone b s‖ ≤ Real.sinc (b/1000*s)^2 := by
    simp only [et]
    rw [sub_zero, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) (by decide)
  have ti : Integrable (tone b) := hi.mono' en.choose_spec.smooth.continuous.aestronglyMeasurable
    (ae_of_all _ le)
  refine ⟨en,ti,(integral_mono ti.norm hi le).trans (hb'.trans ?_)⟩
  rw [div_div_eq_mul_div]
  gcongr
  norm_num

theorem cone_spec (hh : 1 ≤ h) (hb : 1000 ≤ b) (v : ℝ) :
    ‖cone b h v‖ ≤ Real.sinc (b * v / 1000) ^ 24 ∧
    (|v| ≤ 1 / Real.sqrt b → ‖cone b h v‖ = Real.sinc (b * v / 1000) ^ 24) ∧
    (h < |v| → cone b h v = 0) := by
  have hp : 0 < h := by linarith
  unfold cone
  refine ⟨?_, fun hv => ?_, fun hv => pulse_zero hp hv⟩
  · rw [pulse, tone, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      (by decide : Even 24).pow_abs]
    exact mul_le_of_le_one_left ((by decide : Even 24).pow_nonneg _) (veil_le hp v)
  · have hb4 : 4 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by linarith)
    have h4 : |v| ≤ h / 4 := hv.trans (by gcongr)
    rw [pulse, tone, veil_one hp h4, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      (by decide : Even 24).pow_abs]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
