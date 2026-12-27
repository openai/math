module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge.Vertical
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge

open CategoryTheory Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology
open Vol Det Potential

universe u v

variable {α ρ : ℝ}

/-- Admissible disk parameters. -/
structure Shape (α ρ : ℝ) : Prop where
  half : 1/2 ≤ α
  pos : 0 < ρ
  lt : ρ < 1
  angle : α * arcsin ρ < π/2

lemma Shape.apos (h : Shape α ρ) : 0 < α := by linarith [h.half]

private def power (α : ℝ) (z : ℂ) := z ^ (α : ℂ)

private lemma nz {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz
private lemma ang {z : ℂ} (hz : 0 < z.re) : |z.arg| < π/2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz)

private lemma power_pair (ha : 0 < α) {z : ℂ} (hz : z ≠ 0) (h : α * |z.arg| < π) :
    |(power α z).arg| = α * |z.arg| ∧ power α⁻¹ (power α z) = z := by
  have he : |(Complex.log z * α).im| = α * |z.arg| := by
    simp [Complex.log_im, abs_of_pos ha, mul_comm]
  rw [← he] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  unfold power
  constructor
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.log_im, Complex.log_exp h₁ h₂.le, he]
  · rw [← Complex.cpow_mul _ h₁ h₂.le, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, Complex.cpow_one]

private lemma power_an (α : ℝ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (power α) z :=
  analyticAt_id.cpow analyticAt_const (.inl hz)

namespace Shape

variable (h : Shape α ρ)

open scoped ComplexConjugate in
private lemma disk_arg {z : ℂ} (hz : 0 < z.re) (hr : ‖z-1‖ ≤ ρ) :
    |z.arg| ≤ arcsin ρ := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (ang hz)
  have he : ((z-1)*conj z).im = z.im := by simp; ring
  have hs : |sin z.arg| ≤ ρ := by
    rw [Complex.sin_arg, abs_div, abs_norm,
      div_le_iff₀ (norm_pos_iff.mpr (nz hz)), ← he]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    gcongr
  rw [← arcsin_sin h₁.le h₂.le]
  exact abs_le.mpr ⟨by rw [← arcsin_neg]; exact arcsin_le_arcsin (abs_le.mp hs).1,
    arcsin_le_arcsin (abs_le.mp hs).2⟩

include h

private lemma disk_re {z : ℂ} (hz : z ∈ closedBall 1 ρ) : 0 < z.re := by
  have := (Complex.re_le_norm (1-z)).trans_lt
    (lt_of_le_of_lt (by rw [← dist_eq_norm, dist_comm]; exact hz) h.lt)
  simpa using this

private lemma disk_power {z : ℂ} (hz : z ∈ closedBall 1 ρ) :
    0 < (power α z).re ∧ power α⁻¹ (power α z) = z := by
  have hr := h.disk_re hz
  have ha := (mul_le_mul_of_nonneg_left (disk_arg hr (ρ := ρ)
    (by rwa [← dist_eq_norm])) h.apos.le).trans_lt h.angle
  obtain ⟨he,hi⟩ := power_pair h.apos (nz hr) (ha.trans (half_lt_self pi_pos))
  refine ⟨(Complex.abs_arg_lt_pi_div_two_iff.mp (he.trans_lt ha)).resolve_right ?_, hi⟩
  rw [power, Complex.cpow_def_of_ne_zero (nz hr)]
  exact Complex.exp_ne_zero _

private def region (α ρ : ℝ) : Set ℂ := power α '' closedBall 1 ρ
private def jac (α : ℝ) := fderiv ℝ (power α⁻¹)

private lemma compact : IsCompact (region α ρ) :=
  (isCompact_closedBall ..).image_of_continuousOn
    fun _ hz ↦ (power_an _ (h.disk_re hz)).continuousAt.continuousWithinAt

private lemma right {w : ℂ} (hw : w ∈ region α ρ) : 0 < w.re := by
  obtain ⟨z,hz,rfl⟩ := hw
  exact (h.disk_power hz).1

private structure Data (α ρ : ℝ) where
  d : ℝ
  D : ℝ
  M : ℝ
  dp : 0 < d
  ds : d < D
  Mp : 0 < M
  strip : region α ρ ⊆ Complex.re ⁻¹' Icc d D
  bound : ∀ w ∈ region α ρ, |(jac α w).det| ≤ M

private lemma ex : Nonempty (Data α ρ) := by
  have hn : (region α ρ).Nonempty :=
    ⟨_, 1, mem_closedBall_self h.pos.le, rfl⟩
  obtain ⟨w, hw, hm⟩ := h.compact.exists_isMinOn hn Complex.continuous_re.continuousOn
  obtain ⟨v, _, hn'⟩ := h.compact.exists_isMaxOn hn Complex.continuous_re.continuousOn
  have hc : ContinuousOn (fun w ↦ |(jac α w).det|) (region α ρ) :=
    (ContinuousLinearMap.continuous_det.abs.comp_continuousOn (f := jac α) fun w hw ↦
      (power_an _ (h.right hw)).restrictScalars.fderiv.continuousAt.continuousWithinAt)
  obtain ⟨u, _, hu⟩ := h.compact.exists_isMaxOn hn hc
  exact ⟨⟨w.re, v.re+1, |(jac α u).det|+1, h.right hw, (hn' hw).trans_lt (lt_add_one _),
    by positivity, fun _ hz ↦ ⟨hm hz, (hn' hz).trans (lt_add_one _).le⟩,
    fun _ hz ↦ (hu hz).trans (lt_add_one _).le⟩⟩

private def data : Data α ρ := h.ex.some

private def map (α H : ℝ) (x w : ℂ) := x + H * power α⁻¹ w

variable {H : ℝ}

private lemma inj (hH : 0 < H) (x : ℂ) : InjOn (map α H x) (region α ρ) := by
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ e
  unfold map at e
  rw [(h.disk_power hy).2, (h.disk_power hz).2] at e
  rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hH.ne') (add_left_cancel e)]

private lemma covers (hH : 0 < H) (x : ℂ) :
    closedBall (x + H) (ρ*H) ⊆ map α H x '' region α ρ := by
  intro z hz
  have hn := Complex.ofReal_ne_zero.mpr hH.ne'
  have hy : (z-x)/H ∈ closedBall (1 : ℂ) ρ := by
    rw [mem_closedBall, dist_eq_norm, div_sub_one hn, sub_sub, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, div_le_iff₀ hH, ← dist_eq_norm]
    exact hz
  refine ⟨_, ⟨_,hy,rfl⟩, ?_⟩
  rw [map, (h.disk_power hy).2, mul_div_cancel₀ _ hn, add_sub_cancel]

private lemma change (hH : 0 < H) (x : ℂ) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in closedBall (x + H) (ρ*H), g z) ≤ ENNReal.ofReal (H^2 * h.data.M) *
      ∫⁻ w in Complex.re ⁻¹' Icc h.data.d h.data.D, g (map α H x w) := by
  refine (lintegral_mono_set (h.covers hH x)).trans (le_trans ?_
    (mul_le_mul_right (lintegral_mono_set h.data.strip) _))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h.compact.measurableSet
    (f' := fun w ↦ H • jac α w) ?_ (h.inj hH x),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine lintegral_mono_ae ((ae_restrict_mem h.compact.measurableSet).mono fun w hw ↦ ?_)
    apply mul_le_mul_left
    have : (H • jac α w).det = H^2 * (jac α w).det := by
      have eq := LinearMap.det_smul H (jac α w).toLinearMap
      rw [show Module.finrank ℝ ℂ = 2 by simp] at eq
      exact eq
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg H)]
    gcongr
    exact h.data.bound w hw
  · intro w hw
    have ha : AnalyticAt ℝ (power α⁻¹) w :=
      (power_an _ (h.right hw)).restrictScalars
    exact ((ha.differentiableAt.hasFDerivAt.const_smul H).const_add x).hasFDerivWithinAt

private lemma sectorArg {w : ℂ} (hw : 0 < w.re) :
    |(power α⁻¹ w).arg| < π / (2*α) := by
  have ha := h.apos
  have hu : α⁻¹ * |w.arg| < π / (2*α) := by
    rw [show π / (2*α) = α⁻¹ * (π / 2) by ring]
    exact mul_lt_mul_of_pos_left (ang hw) (by positivity)
  have hu' : π / (2*α) ≤ π :=
    div_le_self pi_pos.le (by linarith [h.half])
  rwa [(power_pair (by positivity) (nz hw) (hu.trans_le hu')).1]

end Shape

/-- Tail integral on the original scale. -/
@[expose] def rayTail (α : ℝ) (g : ℝ → ℝ≥0∞) :=
  tail fun t ↦ ENNReal.ofReal (t ^ (α-1)) * g t

private lemma tail_change {d H : ℝ} (ha : 0 < α) (hd : 0 < d) (hH : 0 < H)
    (g : ℝ → ℝ≥0∞) :
    tail (fun t ↦ g (H * t^α⁻¹)) d =
      ENNReal.ofReal (α * H^(-α)) * rayTail α g (d^α⁻¹ * H) := by
  let f r := H^(-α) * r^α
  let s := d^α⁻¹ * H
  have hs : 0 < s := by unfold s; positivity
  have he {r} (hr : 0 < r) : f r = (r/H)^α := by
    rw [div_rpow hr.le hH.le, div_eq_inv_mul, ← rpow_neg hH.le]

  have hm : StrictMonoOn f (Ici s) := by
    intro a ha b hb h
    unfold f
    have : 0 < a := hs.trans_le ha
    gcongr
  have hi : f '' Ici s = Ici d := by
    ext t
    constructor
    · rintro ⟨r,hr,rfl⟩
      have : f s = d := by
        rw [he hs, show s = _ * H from rfl, mul_div_cancel_right₀ _ hH.ne',
          rpow_inv_rpow hd.le ha.ne']
      rw [← this]
      exact hm.monotoneOn self_mem_Ici hr hr
    · intro ht
      have ht0 := hd.trans_le ht
      refine ⟨t^α⁻¹ * H, mem_Ici.mpr ?_, ?_⟩
      · unfold s; gcongr; exact ht
      rw [he (by positivity), mul_div_cancel_right₀ _ hH.ne', rpow_inv_rpow ht0.le ha.ne']
  unfold rayTail tail
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (f' := fun r ↦ H^(-α) * (α * r^(α-1)))
    (fun r hr ↦ ((hasDerivAt_rpow_const (.inl (hs.trans_le hr).ne')).const_mul _
      ).hasDerivWithinAt) hm.injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
  have hr0 := hs.trans_le hr
  unfold f at he
  rw [he hr0, rpow_rpow_inv (by positivity) ha.ne', mul_div_cancel₀ _ hH.ne',
    abs_of_pos (by positivity), ← mul_assoc _ _ (g r),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

variable {P : Probe.{u}} [P.Saturated] {ι : Type v} {X : ι → Ban ℂ P}

/-- Mean of the absolute sum on the sector test disk.
`x` allows translating the setup. -/
@[expose] def avg (f : ∀ i, ℂ → (X i ⟶ X i)) (x : ℂ) (ρ H : ℝ) :=
  ∫⁻ z, V f z ∂area (x + H) (ρ*H)

namespace Shape

variable (h : Shape α ρ)

/-- Dimensionless cutoff for where, in radius, we need the sector bound. -/
def c := (h.data.d/2)^α⁻¹

lemma cp : 0 < h.c := by
  have := h.data.dp
  unfold c; positivity

/-- Implied constant for the sector estimate. -/
def C := h.data.M * (h.data.D - h.data.d) * 480 * α / (ρ^2 * π)

lemma Cp : 0 < h.C := by
  have := h.data.Mp
  have := sub_pos.mpr h.data.ds
  have := h.apos
  have := h.pos
  unfold C; positivity

variable {H : ℝ} {x : ℂ} {g : ℝ → ℝ≥0∞}

private lemma low (hH : 0 < H) {r : ℝ} (hr : h.data.d/2 ≤ r) : h.c * H ≤ H * r^α⁻¹ := by
  have := h.apos
  have := h.data.dp
  rw [mul_comm, c]
  gcongr

variable [Countable ι] {f : ∀ i, ℂ → (X i ⟶ X i)}

/-- The estimate for arbitrary integrable-tail decay in the sector
(even dropping integrability, but of interest when the RHS is finite). -/
lemma estimate (hf : Curve f) (hH : 0 < H)
    (hm : Measurable g) (hg : AntitoneOn g (Ici (h.c * H)))
    (hdec : ∀ z : ℂ, h.c * H ≤ ‖z‖ → |z.arg| < π / (2*α) →
      weight f (x+z) ≤ g ‖z‖) :
    avg f x ρ H ≤ ENNReal.ofReal (h.C * H^(-α)) * rayTail α g (h.c * H) := by
  rcases eq_or_ne (rayTail α g (h.c * H)) ∞ with htop | hfin
  · have := h.Cp
    rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have ha := h.apos
  have hd := h.data.dp
  have hr := h.pos
  let G t := g (H * t^α⁻¹)
  have htail : tail G (h.data.d/2) =
      ENNReal.ofReal (α * H^(-α)) * rayTail α g (h.c * H) :=
    tail_change ha (by positivity) hH g
  have hc : Cap G h.data.d := by
    refine ⟨hd, hm.comp (by fun_prop), ?_, ?_⟩
    · intro r hr s hs he
      exact hg (h.low hH hr) (h.low hH hs) (by
        have : 0 < r := lt_of_lt_of_le (by positivity : 0 < h.data.d/2) hr
        gcongr)
    · rw [htail]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin)
  have han : AnalyticOnNhd ℂ (map α H x) {z | h.data.d ≤ z.re} :=
    fun _ hz ↦ analyticAt_const.add (analyticAt_const.mul (power_an _ (hd.trans_le hz)))
  have hmeas : Measurable (map α H x) := by
    unfold map power
    fun_prop
  have hb (w : ℂ) (hw : h.data.d ≤ w.re) : weight f (map α H x w) ≤ G ‖w‖ := by
    have he : ‖H * power α⁻¹ w‖ = H * ‖w‖^α⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH,
        power, Complex.norm_cpow_real]
    unfold G
    rw [← he]
    apply hdec
    · rw [he]
      exact h.low hH ((half_lt_self hd).le.trans (hw.trans (Complex.re_le_norm w)))
    · rw [Complex.arg_real_mul _ hH]
      exact h.sectorArg (hd.trans_le hw)
  rw [avg, area, lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_right (h.change hH x (V f)) _).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (hf.slab hmeas han hc hb _) _) _).trans_eq ?_
  have := h.data.Mp
  have := sub_pos.mpr h.data.ds
  rw [htail, Scalar.volume_cb _ (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_ofNat (n := 480)]
  simp (disch := positivity) only [← mul_assoc, ← ENNReal.ofReal_mul]
  congr 2
  unfold C
  field_simp

include h in
/-- Little-oh consequence when the weighted tail is integrable. -/
lemma decay (hf : Curve f)
    (hm : Measurable g) (hg : AntitoneOn g (Ioi 0))
    (hi : rayTail α g 1 < ∞)
    (hdec : ∀ z : ℂ, 0 < ‖z‖ → |z.arg| < π / (2*α) →
      weight f (x+z) ≤ g ‖z‖) :
    Tendsto (fun H ↦ ENNReal.ofReal (H ^ α) * avg f x ρ H) atTop (𝓝 0) := by
  have ht : Tendsto (fun H ↦ ENNReal.ofReal h.C * rayTail α g (h.c * H)) atTop (𝓝 0) := by
    simpa [rayTail] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal h.C)
      ((tail_limit hi).comp (tendsto_id.const_mul_atTop h.cp)) (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  have hR := mul_pos h.cp hH
  refine (mul_le_mul_right (h.estimate hf hH hm (hg.mono (Ici_subset_Ioi.mpr hR))
    (fun z hz ↦ hdec z (hR.trans_le hz))) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_left_comm _ h.C, ← rpow_add hH, add_neg_cancel, rpow_zero, mul_one]

variable {q L : ℝ}

private lemma power_tail {s : ℝ} (hq : α < q) (hs : 0 < s) (hL : 0 ≤ L) :
    rayTail α (fun r ↦ ENNReal.ofReal (L * r ^ (-q))) s =
      ENNReal.ofReal (L * (s ^ (α-q) / (q-α))) := by
  have he : α-1 + -q < -1 := by linarith
  unfold rayTail tail
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  calc
    _ = ENNReal.ofReal L * ∫⁻ r in Ioi s, ENNReal.ofReal (r ^ (α-1 + -q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have := hs.trans hr
      dsimp only
      rw [rpow_add this, ENNReal.ofReal_mul hL, ENNReal.ofReal_mul (by positivity),
        mul_left_comm]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt he hs)
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ rpow_nonneg (hs.trans hr).le _),
        integral_Ioi_rpow_of_lt he hs, ← ENNReal.ofReal_mul hL, show α-1 + -q+1 = α-q by ring,
        neg_div, ← div_neg, neg_sub]

/-- Implied constant in the power bound. -/
def powerC (q : ℝ) := h.C * (h.c ^ (α-q) / (q-α))

lemma powerCp (hq : α < q) : 0 < h.powerC q :=
  mul_pos h.Cp (div_pos (rpow_pos_of_pos h.cp _) (sub_pos.mpr hq))

lemma power_bound (hf : Curve f) (hH : 0 < H) (hq : α < q) (hL : 0 ≤ L)
    (hdec : ∀ z : ℂ, h.c * H ≤ ‖z‖ → |z.arg| < π / (2*α) →
      weight f (x+z) ≤ ENNReal.ofReal (L * ‖z‖ ^ (-q))) :
    avg f x ρ H ≤ ENNReal.ofReal (h.powerC q * L * H ^ (-q)) := by
  have hs := mul_pos h.cp hH
  let g r := ENNReal.ofReal (L * r ^ (-q))
  have hg : AntitoneOn g (Ici (h.c * H)) :=
    fun _ hr _ _ he ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (hs.trans_le hr) he (neg_nonpos.mpr (h.apos.trans hq).le)) hL)
  refine (h.estimate hf hH (show Measurable g by unfold g; fun_prop) hg hdec).trans_eq ?_
  unfold g
  have := h.Cp
  rw [power_tail hq hs hL, ← ENNReal.ofReal_mul (by positivity), powerC,
    mul_rpow h.cp.le hH.le]
  conv_rhs =>
    enter [1,2]; rw [show -q = -α + (α-q) by ring, rpow_add hH]
  congr 1
  ring

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge
