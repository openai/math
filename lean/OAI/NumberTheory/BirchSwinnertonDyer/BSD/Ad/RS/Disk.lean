module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicBasic
public import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Disk harmonic extension and sub-mean inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

open Real (circleAverage)
variable {f g : ℂ → ℝ} {c w : ℂ} {r : ℝ}

namespace Poisson

/-- Harmonic extension with specified real part on the circle. -/
def extend (c : ℂ) (r : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℂ := by
  classical
  exact if w ∈ ball c r then
    circleAverage (fun z ↦ herglotzRieszKernel c w z * f z) c r
  else f w

lemma edge (f : ℂ → ℝ) (hw : w ∈ sphere c r) : (extend c r f w).re = f w := by
  have : w ∉ ball c r := by rw [mem_ball, mem_sphere.mp hw]; exact lt_irrefl _
  simp [extend,this]

private lemma ne {z : ℂ} (hz : z ∈ sphere c r) (hw : w ∈ ball c r) : z ≠ w :=
  fun he ↦ (mem_sphere.mp hz).not_lt (he.symm ▸ mem_ball.mp hw)

private lemma ker_cont (hw : w ∈ ball c r) :
    ContinuousOn (herglotzRieszKernel c w) (sphere c r) := by
  simp only [herglotzRieszKernel_fun_def,sub_sub_sub_cancel_right]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ sub_ne_zero.mpr (ne hz hw)

lemma analytic (hf : ContinuousOn f (sphere c r)) :
    AnalyticOnNhd ℂ (extend c r f) (ball c r) := by
  intro w hw
  have hr := pos_of_mem_ball hw
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hf' : ContinuousOn (fun z ↦ (f z:ℂ)) (sphere c r) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have ha := (hasFPowerSeriesOn_cauchy_integral (R:=R)
    ((continuousOn_const (c:=(2:ℂ))).mul hf' |>.circleIntegrable hr.le) hr).analyticOnNhd
  refine ((ha w (by rw [eball_coe]; exact hw)).sub (analyticAt_const (v:=circleAverage (fun z ↦ (f z:ℂ)) c r))).congr ?_

  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  simp only [Pi.sub_apply, extend, _root_.ite_eq_left hv]
  have hi : CircleIntegrable (fun z ↦ herglotzRieszKernel c v z * (f z:ℂ)) c r :=
    ((ker_cont hv).mul hf').circleIntegrable hr.le
  rw [sub_eq_iff_eq_add, ← Real.circleAverage_fun_add hi (hf'.circleIntegrable hr.le),
    Real.circleAverage_eq_circleIntegral hr.ne']
  congr 1
  refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
  simp only [Pi.mul_apply,smul_eq_mul,herglotzRieszKernel_def,sub_sub_sub_cancel_right]
  have hz₁ := sub_ne_zero.mpr (ne hz hv)
  have hz₂ := sub_ne_zero.mpr (ne hz (mem_ball_self hr))
  field_simp
  ring

lemma real_extend (hf : ContinuousOn f (sphere c r)) (hw : w ∈ ball c r) :
    (extend c r f w).re = circleAverage (fun z ↦ poissonKernel c w z * f z) c r := by
  rw [extend, _root_.ite_eq_left hw]
  have hr := pos_of_mem_ball hw
  have hi : CircleIntegrable (fun z ↦ herglotzRieszKernel c w z * (f z:ℂ)) c r :=
    ((ker_cont hw).mul (Complex.continuous_ofReal.comp_continuousOn hf)).circleIntegrable hr.le
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.circleAverage_comp_comm hi]
  simp [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_def]

lemma ker_continuousOn (hw : w ∈ ball c r) :
    ContinuousOn (poissonKernel c w) (sphere c r) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (ker_cont hw)

lemma ker_nonneg (hw : w ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  have : ‖w-c‖ < ‖z-c‖ := by rw [← dist_eq_norm,← dist_eq_norm,mem_sphere.mp hz]; exact hw
  exact div_nonneg (sub_nonneg.mpr (by gcongr)) (sq_nonneg _)

lemma ker_average (hw : w ∈ ball c r) : circleAverage (poissonKernel c w) c r = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  change Complex.ofRealCLM (circleAverage (poissonKernel c w) c r) = _
  rw [← Complex.ofRealCLM.circleAverage_comp_comm
    ((ker_continuousOn hw).circleIntegrable (pos_of_mem_ball hw).le)]
  have he := (diffContOnCl_const (c:=(1:ℂ))).circleAverage_poissonKernel_smul hw
  exact Eq.trans (congrArg (circleAverage · c r) (by ext; simp)) he

private lemma edge_estimate (hf : ContinuousOn f (sphere c r))
    (hw : w ∈ ball c r) {C ε a : ℝ}
    (h : ∀ z ∈ sphere c r, |f z - a| ≤ ε + C * dist z w ^ 2) :
    |(extend c r f w).re - a| ≤ ε + C * (r^2 - dist w c ^ 2) := by
  have hr := (pos_of_mem_ball hw)
  let P := poissonKernel c w
  let d := C * (r^2 - dist w c ^ 2)
  have hc : ContinuousOn P (sphere c r) := ker_continuousOn hw
  have hi : CircleIntegrable (fun z ↦ P z * f z) c r :=
    (hc.mul hf).circleIntegrable hr.le
  have hm (b : ℝ) : CircleIntegrable (fun z ↦ b • P z) c r :=
    ((continuousOn_const (c:=b)).smul hc).circleIntegrable hr.le
  have he : (extend c r f w).re - a =
      circleAverage (fun z ↦ P z * f z - a • P z) c r := by
    rw [real_extend hf hw,Real.circleAverage_fun_sub hi (hm a), Real.circleAverage_fun_smul,
      show circleAverage P c r = 1 from ker_average hw, smul_eq_mul, mul_one]
  rw [he]
  refine (Real.abs_circleAverage_le_circleAverage_abs).trans ?_
  have hd : CircleIntegrable (fun _ ↦ d) c r := continuousOn_const.circleIntegrable hr.le
  apply le_trans (b:=circleAverage (fun z ↦ ε • P z + d) c r)
  · refine Real.circleAverage_mono (hi.sub (hm a)).abs ((hm ε).add hd) ?_
    rw [abs_of_pos hr]
    intro z hz
    change |P z * f z - a * P z| ≤ ε * P z + d
    have he : P z * dist z w ^ 2 = r^2 - dist w c ^ 2 := by
      rw [show P = poissonKernel c w from rfl, poissonKernel_def, sub_sub_sub_cancel_right, ← dist_eq_norm,
        mem_sphere.mp hz, ← dist_eq_norm, ← dist_eq_norm,
        div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (ne hz hw)))]
    have hp := ker_nonneg hw hz
    rw [mul_comm a,← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ P z from hp)]
    refine (mul_le_mul_of_nonneg_left (h z hz) hp).trans ?_
    unfold d
    rw [← he]; exact le_of_eq (by ring)
  · rw [Real.circleAverage_fun_add (hm ε) hd, Real.circleAverage_fun_smul,
      show circleAverage P c r = 1 from ker_average hw,
      smul_eq_mul,mul_one, Real.circleAverage_const]

lemma continuousOn_real (hf : ContinuousOn f (sphere c r)) :
    ContinuousOn (fun w ↦ (extend c r f w).re) (closedBall c r) := by
  intro w hw
  rcases lt_or_eq_of_le (mem_closedBall.mp hw) with hwn|hwe
  · exact (Complex.continuous_re.continuousAt.comp
      (analytic hf w hwn).continuousAt).continuousWithinAt
  have hw : w ∈ sphere c r := hwe
  obtain ⟨D,hD⟩ := (isCompact_sphere c r).bddAbove_image ((hf.sub
    (continuousOn_const (c:=f w))).abs)
  have hbound (z) (hz : z ∈ sphere c r) : |f z - f w| ≤ D := hD ⟨z,hz,rfl⟩
  have : 0 ≤ D := (abs_nonneg _).trans (hbound w hw)
  rw [ContinuousWithinAt,edge f hw]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hf w hw) (ε/2) (by positivity)
  let C := D / (δ/2)^2
  have hC : 0 ≤ C := div_nonneg this (sq_nonneg _)
  have ht : ∀ᶠ v in 𝓝 w, C * (r^2 - dist v c^2) < ε/2 :=
    (isOpen_lt (by fun_prop : Continuous (fun v ↦ C * (r^2 - dist v c^2)))
      continuous_const).mem_nhds (by change C * _ < _; rw [hwe,sub_self,mul_zero]; positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (half_pos hδ)),
    ht.filter_mono nhdsWithin_le_nhds] with v hv hv' ht
  rw [mem_ball] at hv'
  rcases lt_or_eq_of_le (mem_closedBall.mp hv) with hv|hv
  · rw [Real.dist_eq]
    refine (edge_estimate (ε:=ε/2) (C:=C) hf hv ?_).trans_lt (by linarith)
    intro z hz
    rcases le_total (dist z v) (δ/2) with hdist|hdist
    · exact le_add_of_le_of_nonneg (h hz (by linarith [dist_triangle z v w])).le (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((hbound z hz).trans ?_)
      calc
        D = C * (δ/2)^2 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := by gcongr
  · rw [edge f hv]
    exact (h hv (by linarith)).trans (by linarith)

lemma harmonic (hf : ContinuousOn f (sphere c r)) :
    HarmOn (fun w ↦ (extend c r f w).re) (ball c r) :=
  fun w hw ↦ (holAt_complex.mpr (analytic hf w hw)).re

lemma center (hf : ContinuousOn f (sphere c r)) (hr : 0 < r) :
    (extend c r f c).re = circleAverage f c r := by
  rw [real_extend hf (mem_ball_self hr)]
  refine Real.circleAverage_congr_sphere ?_
  rw [abs_of_pos hr]
  intro z hz
  have hp : poissonKernel c c z = 1 := by
    rw [poissonKernel_def, sub_self, norm_zero, zero_pow (by decide), sub_zero,
      sub_zero, ← dist_eq_norm, mem_sphere.mp hz, div_self (by positivity)]
  exact show _ * f z = _ by rw [hp,one_mul]

end Poisson

/-- Disk comparison with real parts of holomorphic functions across
the closed disk implies the circle inequality. No regularity of the
compared function in the interior is required. -/
lemma le_average_of_compare (hf : ContinuousOn f (sphere c r)) (hr : 0 < r)
    (h : ∀ u : ℂ → ℂ, AnalyticOnNhd ℂ u (closedBall c r) →
      (∀ z ∈ sphere c r, f z < (u z).re) → f c ≤ (u c).re) :
    f c ≤ circleAverage f c r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let v := Poisson.extend c r f
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall ..).uniformContinuousOn_of_continuous (Poisson.continuousOn_real hf)) ε hε
  let t := 1-min (δ/(2*r)) (1/2)
  have ht : 0 ≤ t := sub_nonneg.mpr ((min_le_right ..).trans (by norm_num))
  have ht' : t < 1 := sub_lt_self _ (by positivity)
  let p (z : ℂ) := (t : ℂ) * (z-c) + c
  have hp : MapsTo p (closedBall c r) (ball c r) := by
    intro z hz
    rw [mem_ball,dist_eq_norm,show p z = (t : ℂ) * (z-c) + c from rfl,
      add_sub_cancel_right,norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) ht).trans_lt
      (by nlinarith)
  let u (z : ℂ) := v (p z) + ε
  have hu : AnalyticOnNhd ℂ u (closedBall c r) :=
    ((Poisson.analytic hf).comp (fun _ _ ↦ by unfold p; fun_prop) hp).add analyticOnNhd_const
  have he (z) : (u z).re = (Poisson.extend c r f (p z)).re + ε := by simp [u,v]
  rw [← Poisson.center hf hr]
  refine (h u hu ?_).trans (by rw [he, show p c = c by simp [p]])
  intro z hz
  rw [← Poisson.edge f hz, he]
  have hz' := sphere_subset_closedBall hz
  refine sub_lt_iff_lt_add'.mp (lt_of_abs_lt
    (hU z hz' _ (ball_subset_closedBall (hp hz')) ?_))
  rw [dist_eq_norm,show z - p z = ((1-t : ℝ):ℂ) * (z-c) by unfold p; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht'.le),
    ← dist_eq_norm,mem_sphere.mp hz]
  have : 1-t ≤ δ/(2*r) := by simp [t]
  rw [le_div_iff₀ (by positivity)] at this
  linarith

lemma SubOn.le_poisson
    (hf : SubOn f (ball c r)) (hc : ContinuousOn f (closedBall c r))
    (hg : ContinuousOn g (sphere c r)) (he : ∀ z ∈ sphere c r, f z ≤ g z)
    (hw : w ∈ closedBall c r) :
    f w ≤ (Poisson.extend c r g w).re :=
  hf.disk_compare hc (Poisson.harmonic hg) (Poisson.continuousOn_real hg)
    (fun z hz ↦ (he z hz).trans (Poisson.edge g hz).ge) w hw

lemma SubOn.le_average (hf : SubOn f (ball c r))
    (hc : ContinuousOn f (closedBall c r)) (hr : 0 < r) :
    f c ≤ circleAverage f c r := by
  have hg := hc.mono sphere_subset_closedBall
  rw [← Poisson.center hg hr]
  exact hf.le_poisson hc hg (fun _ _ ↦ le_rfl) (mem_closedBall_self hr.le)

lemma HarmOn.eq_poisson (hf : HarmOn f (ball c r))
    (hc : ContinuousOn f (closedBall c r))
    (hg : ContinuousOn g (sphere c r)) (he : EqOn f g (sphere c r))
    (hw : w ∈ closedBall c r) :
    f w = (Poisson.extend c r g w).re :=
  le_antisymm (hf.subOn.le_poisson hc hg (fun _ hz ↦ (he hz).le) hw)
    ((Poisson.harmonic hg).subOn.disk_compare (Poisson.continuousOn_real hg)
      hf hc (fun _ hz ↦ (Poisson.edge g hz).le.trans (he hz).ge) _ hw)

lemma HarmOn.average (hf : HarmOn f (ball c r))
    (hc : ContinuousOn f (closedBall c r)) (hr : 0 < r) :
    circleAverage f c r = f c := by
  have hg := hc.mono sphere_subset_closedBall
  rw [← Poisson.center hg hr]
  exact (hf.eq_poisson hc hg (fun _ _ ↦ rfl) (mem_closedBall_self hr.le)).symm

lemma HarmAt.exists_analytic (hf : HarmAt f c) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u c ∧ f =ᶠ[𝓝 c] (fun z ↦ (u z).re) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually
  have hc : HarmOn f (closedBall c r) := fun _ hz ↦ h hz
  have hg := hc.continuousOn.mono sphere_subset_closedBall
  exact ⟨_,Poisson.analytic hg _ (mem_ball_self hr),
    (eventually_mem_set.mpr (closedBall_mem_nhds c hr)).mono fun _ hz ↦
      (hc.mono ball_subset_closedBall).eq_poisson hc.continuousOn hg (fun _ _ ↦ rfl) hz⟩

lemma eventually_disk {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 c, P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall c r, P z := by
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr z hz using h (closedBall_subset_closedBall hr.2.le hz)

section
variable {X : Type} [TopologicalSpace X] [Surface X]
  {f : X → ℝ} {s : Set X} {x : X}


lemma subOn_of_test (hs : IsOpen s) (h : ∀ x ∈ s, TestAt f x) :
    SubOn f s :=
  fun _ hx ↦ (eventually_mem_set.mpr (hs.mem_nhds hx)).mono h

lemma testAt_of_compare
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ (p : ℂ → X) (c), HolAt p c → p c = x →
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ u : ℂ → ℂ, AnalyticOnNhd ℂ u (closedBall c r) →
          (∀ z ∈ sphere c r, f (p z) < (u z).re) → f x ≤ (u c).re) :
    TestAt f x := by
  refine ⟨hf.self_of_nhds, ?_⟩
  rintro p c hp rfl
  filter_upwards [eventually_mem_nhdsWithin, h p c hp rfl,
    eventually_disk (hp.eventually.and (hp.continuousAt.eventually hf))]
    with r hr h he
  refine le_average_of_compare (f:=f ∘ p) (fun z hz ↦ ?_) hr h
  obtain ⟨hp,hf⟩ := he z (sphere_subset_closedBall hz)
  exact (hf.comp hp.continuousAt).continuousWithinAt


lemma subOn_of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → X → ℝ}
    (hs : IsOpen s) (hF : ∀ᶠ i in l, SubOn (F i) s)
    (ht : TendstoLocallyUniformlyOn F f l s) :
    SubOn f s := by
  have hc := ht.continuousOn (hF.mono fun _ h ↦ h.continuousOn).frequently
  refine subOn_of_test hs fun x hx ↦ ⟨hc.continuousAt (hs.mem_nhds hx),?_⟩
  rintro p c hp rfl
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_disk hp.eventually,
    eventually_disk (hp.continuousAt.eventually (eventually_mem_set.mpr (hs.mem_nhds hx)))]
    with r hr hp hm
  have hp : HolOn p (closedBall c r) := hp
  have hm : MapsTo p (closedBall c r) s := fun z ↦ hm z
  have hr : 0 < r := hr
  apply le_of_forall_pos_le_add
  intro ε hε
  refine le_of_tendsto (ht.tendsto_at hx) ?_
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall ..)).mp (ht.comp p hm hp.continuousOn)
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi hd
  have hi := hi.comp hp hm
  refine ((hi.mono ball_subset_closedBall).le_average hi.continuousOn hr).trans ?_
  have hfp : CircleIntegrable (f ∘ p) c r :=
    ((hc.comp hp.continuousOn hm).mono sphere_subset_closedBall).circleIntegrable hr.le
  have he : CircleIntegrable (fun _ ↦ ε) c r := continuousOn_const.circleIntegrable hr.le
  rw [← Real.circleAverage_const ε c r, ← Real.circleAverage_fun_add hfp he]
  refine Real.circleAverage_mono
    ((hi.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le) (hfp.add he) ?_
  rw [abs_of_pos hr]
  intro z hz
  have hd := hd z (sphere_subset_closedBall hz)
  rw [Real.dist_eq,abs_lt] at hd
  linarith

end


lemma harmAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HarmAt (fun w ↦ Real.log ‖w‖) z := by
  have ha : AnalyticAt ℂ (fun w ↦ Complex.log (w/z)) z :=
    (analyticAt_clog (by rw [div_self hz]; simp)).comp
      (analyticAt_id.div analyticAt_const hz)
  refine ((holAt_complex.mpr ha).re.fun_add
    (harmAt_const (r:=Real.log ‖z‖))).congr ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [Complex.log_re,norm_div, Real.log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz),
    sub_add_cancel]

lemma HolAt.log_norm {X : Type} [TopologicalSpace X] [Surface X] {f : X → ℂ} {x : X}
    (hf : HolAt f x) (hx : f x ≠ 0) :
    HarmAt (fun y ↦ Real.log ‖f y‖) x := (harmAt_log_norm hx).comp hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
