module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge.Wedge


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge

open CategoryTheory Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology
open Vol Det Potential

universe u v

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {P : Probe.{u}} [P.Saturated] {ι : Type v} {X : ι → Ban ℂ P}
  {f : ∀ i, ℂ → (X i ⟶ X i)}
  {α ρ H : ℝ} {x : ℂ}

def curvatureSum (f : ∀ i, ℂ → (X i ⟶ X i)) (s : Set ℂ) :=
  ∑' i, riesz (logd f i) s

variable [Countable ι]

namespace Curve

lemma landing (hf : Curve f) (x : ℂ) (hρ : 0 < ρ) (hH : 0 < H) :
    ∃ z ∈ closedBall (x + H) (ρ*H), V f z ≤ avg f x ρ H := by
  obtain ⟨z,hz,h⟩ := exists_le_setLAverage
    (measure_closedBall_pos volume (x+H) (mul_pos hρ hH)).ne'
    measure_closedBall_lt_top.ne hf.meas.aemeasurable
  refine ⟨z,hz,?_⟩
  simpa [setLAverage_eq, div_eq_mul_inv, mul_comm, avg, area, lintegral_smul_measure] using h

private def k := 25 * π * 80

private lemma kp : 0 < k := by unfold k; positivity

@[no_expose] def diskC := (1 + Scalar.cutoffC) * k

lemma diskCp : 0 < diskC := mul_pos (add_pos one_pos Scalar.cutoffC_pos) kp

/-- Propagate to `c`, allowing that target center to be shifted from
the tip `x`. Taking `c=x` uses weight only in the open `6H` disk. -/
lemma propagate (hf : Curve f) {c : ℂ} (hρ : ρ ∈ Ioo 0 1) (hH : 0 < H)
    (hx : dist x c ≤ H) {M : ℝ≥0∞}
    (hb : ∀ w ∈ ball c (6*H + 2*dist x c), weight f w ≤ M) :
    (∫⁻ w in closedBall c H, V f w) / ENNReal.ofReal (H^2) +
      curvatureSum f (closedBall c H) ≤
      ENNReal.ofReal diskC * (avg f x ρ H + M) := by
  let A := avg f x ρ H
  rcases eq_or_ne A ∞ with he|he
  · rw [show avg f x ρ H = ∞ from he, top_add,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr diskCp).ne']
    exact le_top
  obtain ⟨z,hz,ha⟩ := hf.landing x hρ.1 hH
  let r := 4*H + dist x c
  have hr : 0 < r := by unfold r; positivity
  have hd : dist z c < 2*H + dist x c := by
    have hd := dist_triangle z (x + H) x
    simp [abs_of_pos hH] at hd
    refine (dist_triangle z x c).trans_lt ?_
    nlinarith [mem_closedBall.mp hz, hρ.2]
  have hs : closedBall c (2*H) ⊆ closedBall z r :=
    closedBall_subset_closedBall' (by rw [dist_comm]; unfold r; linarith)
  have hp w (hw : w ∈ closedBall z r) :
      Scalar.pos (logd f) w ≤ 40 * M := by
    refine (hf.positive w).trans (mul_le_mul_right (hb w ?_) _)
    rw [mem_ball]
    have : dist w z ≤ 4*H + dist x c := hw
    linarith [dist_triangle w z c]
  have hi : (∫⁻ w in closedBall c (2*H), V f w) ≤
      ENNReal.ofReal (H^2*k) * (A+M) := by
    refine (lintegral_mono_set hs).trans ((Scalar.total_disk_bound hf.sub hr hp).trans ?_)
    rw [Scalar.volume_cb _ hr.le]
    have hv : ENNReal.ofReal (r^2*π) ≤ ENNReal.ofReal ((5*H)^2*π) := by
      gcongr; unfold r; linarith
    have hm : V f z + 2 * (40*M) ≤ 80 * (A+M) := by
      rw [← mul_assoc, show (2*40 : ℝ≥0∞) = 80 by norm_num, mul_add]
      exact add_le_add (ha.trans (le_mul_of_one_le_left bot_le (by norm_num))) le_rfl
    refine (mul_le_mul' hv hm).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; unfold k; ring
  refine le_trans (add_le_add (ENNReal.div_le_div
    ((lintegral_mono_set (closedBall_subset_closedBall (by linarith))).trans hi) le_rfl)
    ((Scalar.cutoff hf.sub ⟨z,ha.trans_lt (lt_top_iff_ne_top.mpr he)⟩ c hH).trans
      (mul_le_mul_right hi _))) ?_
  have := Scalar.cutoffC_pos
  rw [div_eq_mul_inv, mul_comm _ (Inv.inv _), ← add_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 2
  unfold diskC
  field_simp

lemma disk (hf : Curve f) (x : ℂ) (hρ : ρ ∈ Ioo 0 1) (hH : 0 < H) {M : ℝ≥0∞}
    (hb : ∀ w ∈ ball x (6*H), weight f w ≤ M) :
    (∫⁻ w in closedBall x H, V f w) / ENNReal.ofReal (H^2) +
      curvatureSum f (closedBall x H) ≤
      ENNReal.ofReal diskC * (avg f x ρ H + M) :=
  hf.propagate hρ hH (by simpa using hH.le) (by simpa)

omit [Countable ι] in
lemma pos_growth (hf : Curve f)
    (hw : ∃ p : Growth, ∀ z, weight f z ≤ ENNReal.ofReal (p ‖z‖)) :
    ∃ p : Growth, ∀ z, Scalar.pos (logd f) z ≤ ENNReal.ofReal (p ‖z‖) := by
  obtain ⟨p,hp⟩ := hw
  refine ⟨Growth.const 40 * p, fun z ↦ (hf.positive z).trans ?_⟩
  rw [Growth.mul_apply, Growth.const_apply, abs_of_nonneg (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (hp z) _

end Curve

omit [Countable ι] in
lemma weight_growth (hc : ∃ p : Growth, ∀ z t, 0 ≤ t →
    (∑' i, ocost (f i z - 𝟙 _) (-t)) ≤ ENNReal.ofReal (p (‖z‖ + t))) :
    ∃ p : Growth, ∀ z, weight f z ≤ ENNReal.ofReal (p ‖z‖) := by
  obtain ⟨p,hp⟩ := hc
  refine ⟨Growth.const 7 * smooth p, fun z ↦ ?_⟩
  rw [Growth.mul_apply, Growth.const_apply, abs_of_nonneg (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine weight_le fun t ht ↦ (hp z t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm]
  exact smooth_spec p (norm_nonneg _) ht

lemma someShape (ha : 1/2 ≤ α) : ∃ ρ, Shape α ρ := by
  have h : ∀ᶠ ρ in 𝓝 (0:ℝ), α * arcsin ρ < π/2 :=
    (continuous_const.mul continuous_arcsin).continuousAt.eventually
      (gt_mem_nhds (by dsimp; rw [arcsin_zero, mul_zero]; positivity))
  obtain ⟨ρ,h₁,h₂,h₃⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨ρ,ha,h₂,h₃,h₁⟩

lemma Curve.point (hf : Curve f) {g : ℝ → ℝ≥0∞}
    (ha : 1/2 ≤ α)
    (hm : Measurable g) (hg : AntitoneOn g (Ioi 0))
    (hi : rayTail α g 1 < ∞)
    (hdec : ∀ z : ℂ, 0 < ‖z‖ → |z.arg| < π / (2*α) →
      weight f (x+z) ≤ g ‖z‖) :
    ∃ z, V f z < ∞ := by
  obtain ⟨ρ,h⟩ := someShape ha
  obtain ⟨H,hH,havg⟩ := ((eventually_gt_atTop 0).and
    ((h.decay hf hm hg hi hdec).eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  obtain ⟨z,_,hz⟩ := hf.landing x h.pos hH
  refine ⟨z,hz.trans_lt ?_⟩
  by_contra! he
  exact havg.ne (by rw [top_le_iff.mp he, ENNReal.mul_top (by positivity)])

namespace Shape

variable (h : Shape α ρ) {L q : ℝ}

def areaC (q : ℝ) := π * h.powerC q

lemma areaCp (hq : α < q) : 0 < h.areaC q := mul_pos pi_pos (h.powerCp hq)

/-- Frequent consequence with a power of decay at least two:
the area integral itself stays bounded, and hence so do large-scale
means there. -/
lemma area (hf : Curve f) (hH : 1 ≤ H) (hq : α < q) (hq₂ : 2 ≤ q) (hL : 0 ≤ L)
    (hdec : ∀ z : ℂ, h.c * H ≤ ‖z‖ → |z.arg| < π / (2*α) →
      weight f (x+z) ≤ ENNReal.ofReal (L * ‖z‖ ^ (-q))) :
    (∫⁻ w in closedBall (x+H) (ρ*H), V f w) ≤ ENNReal.ofReal (h.areaC q * L) ∧
    avg f x ρ H ≤ ENNReal.ofReal (h.areaC q * L) := by
  have hp := zero_lt_one.trans_le hH
  have hπ : 1 ≤ π := by linarith [two_le_pi]
  have hv : volume (closedBall (x + H) (ρ*H)) ≤ ENNReal.ofReal (H^2 * π) := by
    rw [Scalar.volume_cb _ (mul_pos h.pos hp).le]
    have := h.pos
    gcongr
    exact mul_le_of_le_one_left hp.le h.lt.le
  suffices ENNReal.ofReal (H^2 * π) * avg f x ρ H ≤ ENNReal.ofReal (h.areaC q * L) by
    rw [← Scalar.disk_eq _ (mul_pos h.pos hp)]
    refine ⟨(mul_le_mul_left hv _).trans this,
      le_trans (le_mul_of_one_le_left bot_le ?_) this⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hπ)
  refine (mul_le_mul_right (h.power_bound hf hp hq hL hdec) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = h.areaC q * L * (H^2 * H^(-q)) := by unfold areaC; ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (mul_nonneg (h.areaCp hq).le hL)
      rw [← rpow_two, ← rpow_add hp]
      exact rpow_le_one_of_one_le_of_nonpos hH (by linarith)

end Shape

lemma shape_half (ha : 1/2 ≤ α) (ha' : α < 3) : Shape α (1/2) := by
  refine ⟨ha,by norm_num,by norm_num,?_⟩
  rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  nlinarith [pi_pos]

private lemma angle_range (ha : 1 < α) :
    π / (2*α) ∈ Ioo 0 (π/2) := by
  have := zero_lt_one.trans ha
  exact ⟨by positivity, by gcongr; linarith⟩

lemma sector_tan (ha : 1 < α) {c : ℝ} (hc : tan (π / (2*α)) ≤ c)
    {z : ℂ} (hz : |z.arg| < π / (2*α)) : |z.im| ≤ c * z.re := by
  obtain ⟨h,h'⟩ := angle_range ha
  rcases Complex.abs_arg_lt_pi_div_two_iff.mp (hz.trans h') with hr|e
  · rw [← div_le_iff₀ hr, ← abs_of_pos hr, ← abs_div, ← Complex.tan_arg]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
    have hm := abs_lt.mp (hz.trans h')
    refine le_trans (abs_le.mpr ⟨?_,?_⟩) hc
    · rw [← tan_neg]
      exact (strictMonoOn_tan ⟨by linarith, by linarith⟩ hm h₁).le
    · exact (strictMonoOn_tan hm ⟨by linarith, h'⟩ h₂).le
  · simp [e]

lemma sector_two {z : ℂ} (hz : |z.arg| < π / (2*2)) : |z.im| ≤ z.re := by
  simpa only [one_mul] using (sector_tan (by norm_num)
    (c := 1) (by norm_num) hz)

lemma sector_wide {c : ℝ} (hc : 1 < c) :
    ∃ α, α < 2 ∧ Shape α (1/2) ∧
      ∀ z : ℂ, |z.arg| < π / (2*α) → |z.im| ≤ c * z.re := by
  have ht : ContinuousAt (fun α ↦ tan (π / (2*α))) 2 := by
    simp_rw [tan_eq_sin_div_cos]
    fun_prop (disch := norm_num)
  obtain ⟨α,hα,h₁,h₂⟩ := (((ht.eventually
    (gt_mem_nhds (a := c) (by norm_num; exact hc))).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ α in 𝓝[<] (2:ℝ), α ∈ Ioo 1 2 from Ioo_mem_nhdsLT (by norm_num))).exists
  have : tan (π / (2*α)) < c := hα
  exact ⟨α,h₂,shape_half (by linarith) (by linarith),fun _ ↦ sector_tan h₁ this.le⟩

lemma sector_margin (hr : ρ ∈ Ioo 0 1) :
    ∃ α, α < 2 ∧ Shape α ρ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ z : ℂ, |z.arg| < π / (2*α) → ε * ‖z‖ ≤ z.re := by
  have h : ∀ᶠ α in 𝓝 (1:ℝ), α * arcsin ρ < π/2 :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using arcsin_lt_pi_div_two.mpr hr.2))
  obtain ⟨α,hα,h₁,h₂⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ α in 𝓝[>] (1:ℝ), α ∈ Ioo 1 2 from Ioo_mem_nhdsGT (by norm_num))).exists
  obtain ⟨hp,hp'⟩ := angle_range h₁
  refine ⟨α,h₂,⟨by linarith,hr.1,hr.2,hα⟩,cos (π / (2*α)),
    cos_pos_of_mem_Ioo ⟨by linarith,hp'⟩,fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with he|he
  · simp [he]
  rw [← le_div_iff₀ (norm_pos_iff.mpr he), ← Complex.cos_arg he, ← Real.cos_abs z.arg]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge
