module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Purely delayed kernels

Smoothing property of far lag, uniformly on varying cylinders. Iterate
commutators as in the Beals criterion. Even left/right frame compositions
stay in a bounded family of delayed kernels: differentiate through the
integral and change variables. To handle clock commutators too, we include
a temporal modulation and allow the amplitudes to depend smoothly on the
reciprocal radius. The phase differences from clock commutation extend
smoothly to radius infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Frame flows -/

abbrev Drift := Option (Fin 4)

namespace Drift

def time (d : Drift) : ℝ → ℝ :=
  if d = some 0 then id else 0

def param : Drift → V 3
  | none => 0
  | some i => Fin.cases 0 (fun j => Pi.single j 1) i

def rot (d : Drift) (s : ℝ) : S3 :=
  S3.exp (s • d.param)

def act (d : Drift) (s : ℝ) (p : ESU) : ESU :=
  (p.1 + d.time s, d.rot s * p.2)

theorem time_zero (d : Drift) : d.time 0 = 0 := by unfold time; split <;> rfl

theorem rot_zero (d : Drift) : d.rot 0 = 1 := by simp [rot, S3.exp_zero]

theorem act_zero (d : Drift) (p) : d.act 0 p = p := by simp [act, time_zero, rot_zero]

theorem act_none (s p) : act none s p = p := by
  simp [act, time, rot, param, S3.exp_zero]

theorem act_time (s p) : act (some 0) s p = (p.1 + s, p.2) := by
  simp [act, time, rot, param, S3.exp_zero]

theorem cd_time (d : Drift) : ContDiff ℝ ∞ d.time := by
  unfold time; split
  · exact contDiff_id
  · exact contDiff_const

theorem plot_rot (d : Drift) (s) : Plot d.rot s :=
  (cdAt_flat_iff.mp (sph.cdAt_iff_incl.mp (S3.cd_exp _))).comp _
    (contDiffAt_id.smul contDiffAt_const)

theorem flow {f : ESU → E} {p} (hf : CmAt ESU 1 f p) (i) :
    HasDerivAt (fun s => f (act (some i) s p)) (Ederiv i f p) 0 := by
  rcases p with ⟨t, q⟩
  cases i using Fin.cases with
  | zero =>
    simp_rw [act_time]
    simpa using!
      (hasDerivAt_Ederiv hf).scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (add_zero _).symm
  | succ i =>
    rw [Ederiv_space hf]
    simpa [act, param, time, rot] using
      S3.hasDerivAt_Qflow_zero (hf.slice_right (sph.reg _ _)) i

end Drift

theorem StagePlot.drift {p : P → ESU} {s : P → ℝ} {x}
    (hp : StagePlot p x) (d : Drift) (hs : ContDiffAt ℝ ∞ s x) :
    StagePlot (fun y => d.act (s y) (p y)) x :=
  ⟨hp.fst.add (d.cd_time.contDiffAt.comp _ hs),
   ((d.plot_rot _).comp hs).mul hp.snd⟩

/-- Parameter-dependent one-variable derivative. -/
theorem cd_derivative {f : P → ℝ → F} {x s}
    (hf : ContDiffAt ℝ ∞ (fun z : P × ℝ => f z.1 z.2) (x,s)) :
    ContDiffAt ℝ ∞ (fun y => deriv (f y) s) x :=
  (ContDiffAt.fderiv (f := f) hf contDiffAt_const (by simp)).clm_apply contDiffAt_const

theorem derive {f : ℝ → F} {x} (hf : ContDiffAt ℝ ∞ f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by simp)).hasDerivAt

theorem apply_derivative {f : ℝ → E →L[ℝ] F} {f' x} (h : HasDerivAt f f' x) (v : E) :
    HasDerivAt (fun s => f s v) (f' v) x := by
  simpa using h.clm_apply (hasDerivAt_const x v)

theorem Leibniz.derivative {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℝ → X → F} {s} {g : X → F} (h : Leibniz μ f s)
    (hd : ∀ z, HasDerivAt (fun r => f r z) (g z) s) :
    HasDerivAt (fun r => ∫ z, f r z ∂μ) (∫ z, g z ∂μ) s := by
  have he : _root_.deriv (fun r => ∫ z, f r z ∂μ) s = ∫ z, g z ∂μ :=
    (h.deriv 1).trans (integral_congr_ae (.of_forall fun z => (hd z).deriv))
  rw [← he]
  exact derive h.smooth

open Micro Ultra
variable {I J : Type} [Fintype I] [Fintype J]

namespace Distant

abbrev Family (I J : Type) [Fintype I] [Fintype J] :=
  ℝ → S3 → ℝ → S3 → Hom I J

variable {A : Family I J}

structure Good (A : Family I J) : Prop where
  smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ l : P → ℝ} {q r} {x}
    (hρ : ContDiffAt ℝ ∞ ρ x) (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hr : Plot r x) :
    ContDiffAt ℝ ∞ (fun y => A (ρ y) (q y) (l y) (r y)) x
  support : ∃ δ : ℝ, 0 < δ ∧ ∀ {ρ q l r}, A ρ q l r ≠ 0 → l ∈ Icc δ (1/4)
  linear (ρ q l r) (a : ℂ) (v) : A ρ q l r (a • v) = a • A ρ q l r v

def rho [Period] : ℝ := Period.rad⁻¹

def kernel (A : Family I J) [Period] : Lag (Arr I) (Arr J) := ⟨0, A rho⟩

def op (A : Family I J) (n : ℤ) : PerOp I J := (kernel A).spec n

namespace Good

theorem valid [Period] (h : Good A) : (kernel A).Valid where
  near_smooth _ _ _ := contDiffAt_const
  near_supp hn := (hn rfl).elim
  transverse := ⟨1, by norm_num, fun _ _ _ _ _ _ => rfl⟩
  far_smooth q _ r := h.smooth contDiffAt_const
    (Plot.decode q contDiffAt_fst rfl) contDiffAt_snd.fst
    (Plot.decode r contDiffAt_snd.snd rfl)
  far_supp :=
    let ⟨d,hp,hd⟩ := h.support
    ⟨d,hp,fun hn => hd hn⟩

theorem cx [Period] (h : Good A) : (kernel A).CX := by
  rintro q l (_|r) a x
  · exact (smul_zero a).symm
  · exact h.linear ..

/-- The integration measure in lag and input-space variables. -/
def μ : Measure ESU := volume.prod prob3

private theorem diff {G : ℝ → ESU → F} {g : ESU → F}
    (hc : ∀ z, ContDiffAt ℝ ∞ (fun w : ℝ × Ambient => G w.1 (unpack w.2)) (0,amb z))
    (hd : ∀ z, HasDerivAt (fun s => G s z) (g z) 0)
    (hs : ∀ᶠ s in 𝓝 0, ∀ z, G s z ≠ 0 → z.1 ∈ Icc (-1) 1) :
    HasDerivAt (fun s => ∫ z, G s z ∂μ) (∫ z, g z ∂μ) 0 := by
  let K : Set ESU := Icc (-1) 1 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have h0 : ∀ᶠ s in 𝓝 0, ∀ z, z ∉ K → G s z = 0 :=
    hs.mono fun s h z hz => not_ne_iff.mp fun hn => hz ⟨h z hn, mem_univ _⟩
  have hg z (hz : z ∉ K) : g z = 0 :=
    (hd z).unique ((hasDerivAt_const (0:ℝ) (0:F)).congr_of_eventuallyEq
      (h0.mono fun _ he => he z hz))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; unfold μ; exact hK.measure_lt_top⟩
  have hl : Leibniz (μ.restrict K) G 0 :=
    leibniz hK (ae_restrict_mem hK.measurableSet)
      (cm_amb (k := ∞)).continuous unpack_amb fun z _ => hc z
  exact (hl.derivative hd).congr_of_eventuallyEq
    (h0.mono fun _ he => (setIntegral_eq_integral_of_forall_compl_eq_zero he).symm)

private def body [Period] (A : Family I J) (f : ESU → Arr I) (p z : ESU) : Arr J :=
  A rho p.2 z.1 z.2 (f (p.1 - z.1, z.2))

variable {f : ESU → Arr I}

private theorem body_supp [Period] (h : Good A) {p z : ESU} (hn : body A f p z ≠ 0) :
    z.1 ∈ Ioc 0 (1/4) :=
  let ⟨_, hp, hs⟩ := h.support
  let ⟨hl, hr⟩ := hs (clm_ne hn)
  ⟨hp.trans_le hl, hr⟩

private theorem integrable [Period] (h : Good A) (hf : Cm ESU ∞ f) (p) :
    Integrable (body A f p) μ := by
  have ht : Tame (body A f p) :=
    h.valid.tame_far (.of_continuous hf.continuous) p
  unfold μ
  exact ht.integrable_supp (isCompact_Icc.prod isCompact_univ)
    fun _ hn => ⟨Ioc_subset_Icc_self (h.body_supp hn), mem_univ _⟩

private theorem playback [Period] (h : Good A) (hf : Cm ESU ∞ f) (n p) :
    (kernel A).play n f p = tchar n p.1 • ∫ z, body A f p z ∂μ := by
  have he : (kernel A).nearAct f p = 0 := by simp [nearAct, kernel]
  rw [play, act, he, zero_add, farAct]
  unfold μ
  rw [integral_prod _ (h.integrable hf p)]
  refine congrArg (_ • ·) (setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun l => ∫ r, body A f p (l,r) ∂prob3) ?_)
  intro l hl
  have hz (r) : body A f p (l,r) = 0 := not_ne_iff.mp fun hn => hl (h.body_supp hn).1
  simp [hz]

private theorem smooth_drift (hf : Cm ESU ∞ f) (d : Drift) (s : ℝ) :
    Cm ESU ∞ (fun p => f (d.act s p)) := fun p =>
  cmAt_iff_stage.mpr (((StagePlot.decode p).drift d contDiffAt_const).post (hf _))

private theorem diff_input [Period] (h : Good A) (hf : Cm ESU ∞ f) (n p i) :
    HasDerivAt (fun s => (kernel A).play n (fun y => f (Drift.act (some i) s y)) p)
      ((kernel A).play n (Ederiv i f) p) 0 := by
  simp_rw [h.playback (smooth_drift hf (some i) _), h.playback (hf.Ederiv _)]
  apply HasDerivAt.const_smul (tchar n p.1)
    (f := fun s => ∫ z, body A (fun y => f (Drift.act (some i) s y)) p z ∂μ)
  apply diff
  · intro z
    have hz := (StagePlot.decode z).comp (g := Prod.snd) (z := ((0:ℝ),amb z)) contDiffAt_snd
    have hy : StagePlot (fun w => (p.1 - (unpack w.2).1, (unpack w.2).2)) ((0:ℝ), amb z) :=
      ⟨contDiffAt_const.sub hz.fst, hz.snd⟩
    exact (h.smooth contDiffAt_const Plot.const hz.fst hz.snd).clm_apply
      ((hy.drift (some i) contDiffAt_fst).post (hf _))
  · intro z
    exact (A rho p.2 z.1 z.2).hasFDerivAt.comp_hasDerivAt _
      (Drift.flow ((hf _).of_le (by simp)) i)
  · exact .of_forall fun _ _ hn => Icc_subset_Icc (by norm_num) (by norm_num)
      (Ioc_subset_Icc_self (h.body_supp hn))

section Roll

private def wave (n : ℤ) (ρ s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℝ) * ρ * s : ℝ))

private theorem smooth_wave (n : ℤ) {ρ s : P → ℝ} {x}
    (hρ : ContDiffAt ℝ ∞ ρ x) (hs : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => wave n (ρ y) (s y)) x :=
  (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_const.mul hρ).mul hs))).cexp

private theorem wave_rho [Period] (n s) : wave n rho s = tchar n s := by
  unfold wave tchar rho tau
  congr 1
  push_cast
  ring

variable (d e : Drift) (n : ℤ)

/-- Amplitude for drift on the left (output) and right (input). -/
private def roll (A : Family I J) (s : ℝ) : Family I J :=
  fun ρ q l r => wave n ρ (d.time s) •
    A ρ (d.rot s * q) (l + (d.time s + e.time s)) ((e.rot s)⁻¹ * r)

private def changeRate (A : Family I J) : Family I J :=
  fun ρ q l r => deriv (fun s => roll d e n A s ρ q l r) 0

private theorem smooth_roll (h : Good A) {ρ s l : P → ℝ} {q r} {x}
    (hs : ContDiffAt ℝ ∞ s x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hr : Plot r x) :
    ContDiffAt ℝ ∞ (fun y => roll d e n A (s y) (ρ y) (q y) (l y) (r y)) x := by
  have ht := d.cd_time.contDiffAt.comp _ hs
  exact (smooth_wave n hρ ht).smul
    (h.smooth hρ (((d.plot_rot _).comp hs).mul hq)
      (hl.add (ht.add (e.cd_time.contDiffAt.comp _ hs)))
      (((e.plot_rot _).comp hs).inv.mul hr))

private theorem rate (h : Good A) (ρ q l r) :
    HasDerivAt (fun s => roll d e n A s ρ q l r)
      (changeRate d e n A ρ q l r) 0 :=
  derive (h.smooth_roll d e n contDiffAt_id contDiffAt_const Plot.const contDiffAt_const Plot.const)

private theorem good_rate (h : Good A) : Good (changeRate d e n A) where
  smooth hρ hq hl hr :=
    cd_derivative (h.smooth_roll d e n contDiffAt_snd
      (hρ.comp _ contDiffAt_fst) (hq.comp contDiffAt_fst)
      (hl.comp _ contDiffAt_fst) (hr.comp contDiffAt_fst))
  support := by
    obtain ⟨δ, hp, hs⟩ := h.support
    refine ⟨δ, hp, ?_⟩
    intro ρ q l r hn
    by_contra hc
    apply hn
    refine (h.rate d e n ρ q l r).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun s => l + (d.time s + e.time s)) (𝓝 0) (𝓝 l) := by
      have hf : Continuous (fun s => l + (d.time s + e.time s)) :=
        continuous_const.add (d.cd_time.continuous.add e.cd_time.continuous)
      simpa [Drift.time_zero] using hf.tendsto 0
    filter_upwards [ht.eventually (isClosed_Icc.isOpen_compl.mem_nhds hc)] with s hx
    unfold roll
    exact smul_eq_zero_of_right _ (not_ne_iff.mp fun he => hx (hs he))
  linear ρ q l r a v := by
    have hd := apply_derivative (h.rate d e n ρ q l r)
    apply (hd (a • v)).unique
    refine ((hd v).const_smul a).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [roll, Pi.smul_apply, smul_apply, h.linear]
    rw [smul_comm]

private theorem translate (t : ℝ) (q : S3) (g : ESU → F) :
    (∫ z : ESU, g (z.1 + t, q * z.2) ∂μ) = ∫ z, g z ∂μ := by
  have hm := (measurePreserving_add_right volume t).prod (S3.prob_mp_mul_left q)
  exact hm.integral_comp (hm.measurable.measurableEmbedding
    (fun _ _ he => Prod.ext (add_right_cancel (congrArg Prod.fst he))
      (mul_left_cancel (congrArg Prod.snd he)))) g

private theorem rolling [Period] (h : Good A) (hf : Cm ESU ∞ f) (p s) :
    (kernel A).play n (fun y => f (e.act s y)) (d.act s p) =
      tchar n p.1 • ∫ z, body (roll d e n A s) f p z ∂μ := by
  rw [h.playback (smooth_drift hf e s),
    ← translate (d.time s + e.time s) ((e.rot s)⁻¹)]
  dsimp only [body, Drift.act, roll]
  rw [tchar_add, mul_smul]
  congr 1
  rw [← integral_smul, wave_rho]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he : p.1 + d.time s - (z.1 + (d.time s + e.time s)) + e.time s = p.1 - z.1 := by ring
  simp only [he, mul_inv_cancel_left, smul_apply]

private theorem diff_roll [Period] (h : Good A) (hf : Cm ESU ∞ f) (p) :
    HasDerivAt (fun s => (kernel A).play n (fun y => f (e.act s y)) (d.act s p))
      ((kernel (changeRate d e n A)).play n f p) 0 := by
  rw [(h.good_rate d e n).playback hf]
  simp_rw [h.rolling d e n hf]
  apply HasDerivAt.const_smul (tchar n p.1)
    (f := fun s => ∫ z, body (roll d e n A s) f p z ∂μ)
  apply diff
  · intro z
    have hz := (StagePlot.decode z).comp (g := Prod.snd) (z := ((0:ℝ),amb z)) contDiffAt_snd
    have hy : StagePlot (fun w => (p.1 - (unpack w.2).1, (unpack w.2).2)) ((0:ℝ), amb z) :=
      ⟨contDiffAt_const.sub hz.fst, hz.snd⟩
    exact (h.smooth_roll d e n contDiffAt_fst contDiffAt_const Plot.const hz.fst hz.snd).clm_apply
      (hy.post (hf _))
  · exact fun z => apply_derivative (h.rate d e n ..) _
  · have ht : Tendsto (fun s => d.time s + e.time s) (𝓝 0) (𝓝 0) := by
      simpa [Drift.time_zero] using! (d.cd_time.continuous.add e.cd_time.continuous).tendsto 0
    obtain ⟨δ, hp, hs⟩ := h.support
    filter_upwards [ht.eventually (Icc_mem_nhds (by norm_num : -(1/2:ℝ) < 0)
      (by norm_num : (0:ℝ) < 1/2))] with s ht z hz
    have hm := clm_ne hz
    unfold roll at hm
    obtain ⟨hl, hr⟩ := hs (right_ne_zero_of_smul hm)
    constructor <;> linarith [ht.1, ht.2]

variable [BaseAPI]

theorem left (h : Good A) (i) :
    ∃ B, Good B ∧ ∀ [Period], frameOp i ⊚ op A n = op B n := by
  refine ⟨_, h.good_rate (some i) none n, fun [_] => MatOp.ext_col fun b => ?_⟩
  have hf := cm_cWave b
  have hg := h.valid.cm_play hf n
  have hp := h.valid.per_play (.of_continuous hf.continuous) (CRep.wave b).per n
  unfold op
  rw [MatOp.mul_col, spec_col, spec_col, ← coeff_Ederiv hp (hg.of_le (by simp))]
  refine congrArg coeff (funext fun p => ?_)
  have hd := h.diff_roll (some i) none n hf p
  simp only [Drift.act_none] at hd
  exact (Drift.flow ((hg p).of_le (by simp)) i).unique hd

theorem right (h : Good A) (i) :
    ∃ B, Good B ∧ ∀ [Period], op A n ⊚ frameOp i = op B n := by
  refine ⟨_, h.good_rate none (some i) n, fun [_] => MatOp.ext_col fun b => ?_⟩
  have hf := cm_cWave b
  have hg := hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hp := ((CRep.wave b).frame hg i).per
  unfold op
  rw [MatOp.mul_col, ← MatOp.ap_unit, ← coeff_cWave,
    ← coeff_Ederiv (CRep.wave b).per hg,
    h.valid.spec_coeff h.cx n (.of_continuous (hf.Ederiv i).continuous) hp, spec_col]
  refine congrArg coeff (funext fun p => ?_)
  have hd := h.diff_roll none (some i) n hf p
  simp only [Drift.act_none] at hd
  exact (h.diff_input hf n p i).unique hd

end Roll

section Modulate
open SmoothBranching.Extensions

private abbrev Weight := ℝ → S3 → ℝ → S3 → ℂ

private def tint (A : Family I J) (b : Weight) : Family I J :=
  fun ρ q l r => b ρ q l r • A ρ q l r

private theorem good_tint (h : Good A) {b : Weight}
    (hb : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ l : P → ℝ} {q r} {x},
      ContDiffAt ℝ ∞ ρ x → Plot q x → ContDiffAt ℝ ∞ l x → Plot r x →
        ContDiffAt ℝ ∞ (fun y => b (ρ y) (q y) (l y) (r y)) x) :
    Good (tint A b) where
  smooth hρ hq hl hr := (hb hρ hq hl hr).smul (h.smooth hρ hq hl hr)
  support :=
    let ⟨δ, hp, hs⟩ := h.support
    ⟨δ, hp, fun hn => hs (right_ne_zero_of_smul hn)⟩
  linear ρ q l r a v := by simp only [tint, smul_apply, h.linear]; rw [smul_comm]

private theorem comm [Period] [BaseAPI] (h : Good A) (n : ℤ)
    {g : ESU → ℂ} (hg : Cm ESU ∞ g) (hp : Per g) {b : Weight} (hb : Good (tint A b)) (k : ℤ)
    (he : ∀ p l r, g p - g (p.1 - l, r) = tchar k p.1 * b rho p.2 l r) :
    scalarOp g ⊚ op A n - op A n ⊚ scalarOp g = op (tint A b) (n+k) := by
  apply MatOp.ext_col
  intro i
  have hf := cm_cWave i
  let v q := g q • cWave i q
  have hv : Cm ESU ∞ v := hg.smul hf
  have hq : Per v := fun q => by simp only [v, hp q, (CRep.wave i).per q]
  unfold op
  rw [MatOp.sub_col, MatOp.mul_col, MatOp.mul_col, spec_col, scalarOp_col, spec_col,
    scalarOp_coeff (memLp_cylVol hg.continuous) (memLp_cylVol (h.valid.cm_play hf n).continuous),
    h.valid.spec_coeff h.cx n (.of_continuous hv.continuous) hq, ← map_sub]
  refine congrArg coeff (funext fun p => ?_)
  rw [Pi.sub_apply, h.playback hf, h.playback hv, hb.playback hf,
    smul_comm (g p), ← smul_sub, tchar_freq_add, mul_smul]
  refine congrArg (_ • ·) ?_
  have hi : Integrable (fun z => g p • body A (cWave i) p z) μ := (h.integrable hf p).smul (g p)
  rw [← integral_smul, ← integral_sub hi (h.integrable hv p),
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [body, tint, v]
  rw [h.linear, ← sub_smul, he, smul_apply, mul_smul]

private def wavePair (k : ℤ) (z : ℝ × ℝ) : ℂ := wave k z.1 z.2

private theorem wavePair_cd (k : ℤ) (x) : ContDiffAt ℝ ∞ (wavePair k) x :=
  smooth_wave k contDiffAt_fst contDiffAt_snd

private def chord (k : ℤ) (ρ l : ℝ) : ℂ :=
  segDeriv (wavePair k) (ρ,-l) (0,-l) (-1,0)

private theorem chord_cd (k) {ρ l : P → ℝ} {x}
    (hρ : ContDiffAt ℝ ∞ ρ x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun y => chord k (ρ y) (l y)) x :=
  (TendsCAt.segDeriv (l := pure ()) (hρ.prodMk hl.neg).tendsCAt
    ((contDiffAt_const (c := (0:ℝ))).prodMk hl.neg).tendsCAt
    (fun z _ => (wavePair_cd k z).tendsCAt) (by simp) (by simp)).contDiffAt.clm_apply
    contDiffAt_const

private theorem chord_eq [Period] (k l) :
    chord k rho l = Period.rad * (1 - tchar k (-l)) := by
  have he : ((-1,0) : ℝ × ℝ) = Period.rad • ((0,-l) - (rho,-l)) := by
    ext <;> simp [rho, Period.rad_pos.ne']
  rw [chord, he, map_smul, segDeriv_apply_sub
    (fun z _ => (wavePair_cd k z).of_le (by simp)), Complex.real_smul,
    wavePair, wavePair, wave_rho]
  simp [wave]

theorem clock [BaseAPI] (h : Good A) (n : ℤ) (d : Bool) :
    ∃ B, Good B ∧ ∃ m, ∀ [Period], (Touch.clock d).ad (op A n) = op B m := by
  let k := if d then (1:ℤ) else -1
  let b : Weight := fun ρ _ l _ => chord k ρ l
  have hb : Good (tint A b) := h.good_tint fun hρ _ hl _ => chord_cd _ hρ hl
  refine ⟨_, hb, n+k, fun [_] => h.comm n (g := clockFn d) ?_ ?_ hb k ?_⟩
  · exact cm_const.mul (cm_tchar k)
  · intro p
    dsimp only [clockFn, ESU.shift]
    rw [periodic_tchar]
  · intro p l r
    change Period.rad * tchar k p.1 - Period.rad * tchar k (p.1-l) =
      tchar k p.1 * chord k rho l
    rw [chord_eq, sub_eq_add_neg p.1, tchar_add]
    ring

private theorem smooth_coord {q : P → S3} {x} (hq : Plot q x) (i) :
    ContDiffAt ℝ ∞ (fun y => ((q y).1 i : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp hq.val i)

theorem coord [BaseAPI] (h : Good A) (n : ℤ) (i) :
    ∃ B, Good B ∧ ∃ m, ∀ [Period], (Touch.coord i).ad (op A n) = op B m := by
  let b : Weight := fun _ q _ r => (q.1 i : ℂ) - (r.1 i : ℂ)
  have hb : Good (tint A b) := h.good_tint fun _ hq _ hr =>
    (smooth_coord hq i).sub (smooth_coord hr i)
  have hg : Cm ESU ∞ (fun p => (p.2.1 i : ℂ)) :=
    fun p => cmAt_iff_stage.mpr (smooth_coord (StagePlot.decode p).snd i)
  exact ⟨_, hb, n+0, fun [_] => h.comm n hg (fun _ => rfl) hb 0 (by simp [b])⟩

end Modulate

private theorem continuous (h : Good A) :
    Continuous (fun z : ESU × ESU => A z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hc := (cm_amb (k := ∞)).continuous
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hf := (StagePlot.decode z.1).comp (g := Prod.fst)
    (z := (amb z.1, amb z.2)) contDiffAt_fst
  have hg := (StagePlot.decode z.2).comp (g := Prod.snd)
    (z := (amb z.1, amb z.2)) contDiffAt_snd
  simpa only [Function.comp_def, unpack_amb] using
    (h.smooth hf.fst hf.snd hg.fst hg.snd).continuousAt.comp (x := z)
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousAt

theorem mbd [BaseAPI] (h : Good A) (n) : ∃ C, ∀ [Period], MBd 1 1 (op A n) C := by
  have hc : IsCompact (X := ESU × ESU)
      ((Icc 0 1 ×ˢ univ) ×ˢ (Icc 0 (1/2) ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨_, fun [_] => h.valid.mbd_spec h.cx n (le_max_left 0 C) ?_⟩
  rintro q ⟨l,v|r⟩ hz
  · exact (norm_zero (E := Hom I J)).trans_le (le_max_left ..)
  · have hr : rho ∈ Icc 0 1 :=
      ⟨inv_nonneg.mpr Period.rad_pos.le, inv_le_one_of_one_le₀ Period.valid⟩
    exact (hb ((rho,q),(l,r)) ⟨⟨hr, mem_univ _⟩, hz.1, mem_univ _⟩).trans (le_max_right ..)

end Good

/-! ## All-orders bounds -/

/-- Additive span, allowing several modulations at once. -/
inductive Span : PerOp I J → Prop
  | atom {A : Family I J} (h : Good A) (n : ℤ) : Span (op A n)
  | zero : Span 0
  | sub {T S : PerOp I J} : Span T → Span S → Span (T - S)

namespace Span

variable {T S : PerOp I J}

theorem congr (h : Span T) (he : ∀ [Period], S = T) : Span S := by
  have he' : @S = @T := by funext; exact he
  exact he' ▸ h

theorem add (h : Span T) (g : Span S) : Span (T + S) :=
  (h.sub (zero.sub g)).congr (by simp)

theorem sum {X : Type} (T : [Period] → X → COp I J)
    (h : ∀ i, Span (T i)) (s : Finset X) :
    Span (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I) (J := J))
  | insert i s hi ih => exact ((h i).add ih).congr (by simp [hi])

variable [BaseAPI]

theorem left (h : Span @T) (i) : Span (frameOp i ⊚ T) := by
  induction h with
  | atom h n =>
    obtain ⟨_, hb, he⟩ := h.left n i
    exact (atom hb n).congr he
  | zero => exact zero.congr (by simp)
  | sub _ _ a b => exact (a.sub b).congr (fun [_] => MatOp.mul_sub ..)

theorem right (h : Span @T) (i) : Span (T ⊚ frameOp i) := by
  induction h with
  | atom h n =>
    obtain ⟨_, hb, he⟩ := h.right n i
    exact (atom hb n).congr he
  | zero => exact zero.congr (by simp)
  | sub _ _ a b => exact (a.sub b).congr (fun [_] => MatOp.sub_mul ..)

theorem ad (h : Span @T) (u : Touch) : Span (u.ad T) := by
  induction h with
  | atom h n =>
    cases u with
    | frame i => exact ((atom h n).left i).sub ((atom h n).right i)
    | clock d =>
      obtain ⟨_, hb, m, he⟩ := h.clock n d
      exact (atom hb m).congr he
    | coord i =>
      obtain ⟨_, hb, m, he⟩ := h.coord n i
      exact (atom hb m).congr he
  | zero => exact zero.congr (by simp [Touch.ad])
  | sub _ _ a b =>
    refine (a.sub b).congr (fun [_] => ?_)
    unfold Touch.ad
    rw [MatOp.sub_mul, MatOp.mul_sub, sub_sub_sub_comm]

theorem test (h : Span T) (l) : Span (Touch.test l T) := by
  induction l with
  | nil => simpa using h
  | cons u _ ih => exact (ih.ad u).congr (by simp)

private theorem lapLeft (h : Span T) : Span (MatOp.weight (full 2) ⊚ T) := by
  have hl i : Span ((frameOp i ⊚ frameOp i) ⊚ T) :=
    ((h.left i).left i).congr (fun [_] => (rowFin_frameOp i).mul_assoc ..)
  refine (h.sub (sum _ hl Finset.univ)).congr (fun [_] => ?_)
  rw [← frameOp_lap, MatOp.sub_mul, MatOp.one_mul, MatOp.sum_mul]

private theorem lapRight (h : Span T) : Span (T ⊚ MatOp.weight (full 2)) := by
  have hl i : Span (T ⊚ frameOp i ⊚ frameOp i) :=
    ((h.right i).right i).congr (fun [_] => ((colFin_frameOp i).mul_assoc ..).symm)
  refine (h.sub (sum _ hl Finset.univ)).congr (fun [_] => ?_)
  rw [← frameOp_lap, MatOp.mul_sub, MatOp.mul_one, MatOp.mul_sum]

private theorem basic (h : Span @T) : ∃ C, ∀ [Period], MBd 1 1 T C := by
  induction h with
  | atom h n => exact h.mbd n
  | zero => exact ⟨_, fun [_] => MBd.zero⟩
  | sub _ _ a b =>
    obtain ⟨_, ha⟩ := a
    obtain ⟨_, hb⟩ := b
    exact ⟨_, fun [_] => MBd.sub ha hb⟩

omit [BaseAPI] in
private theorem assoc {X Y Z : Type} (U : MatOp Y Z) (w : Wt Y) (V : MatOp X Y) :
    (U ⊚ MatOp.weight w) ⊚ V = U ⊚ MatOp.weight w ⊚ V := MatOp.mul_diag_assoc ..

omit [BaseAPI] [Fintype I] [Fintype J] in
private theorem step [Period] {s C : ℝ} {U : COp I J}
    (h : MBd (full (-s)) (full s)
      ((MatOp.weight (full 2) ⊚ U) ⊚ MatOp.weight (full 2)) C) :
    MBd (full (-(s+2))) (full (s+2)) U C := by
  have hr := MBd.weight (full (I := I) (-2)) (full (-s))
  rw [← full.add, show -s + -2 = -(s+2) by ring] at hr
  have hl := MBd.weight (full (I := J) (-2)) (full (s+2))
  rw [← full.add, add_neg_cancel_right] at hl
  have hv := hl.mul (h.mul hr)
  rwa [assoc, MatOp.weight_mul_weight, ← full.add, add_neg_cancel, full.zero,
    MatOp.weight_one, MatOp.mul_one, ← assoc, MatOp.weight_mul_weight,
    ← full.add, neg_add_cancel, full.zero, MatOp.weight_one, MatOp.one_mul,
    mul_one, one_mul] at hv

private theorem grow (h : Span T) (n : ℕ) :
    ∃ C, ∀ [Period], MBd (full (-(n*2))) (full (n*2)) T C := by
  induction n generalizing T with
  | zero => simpa [SobWt.zero] using h.basic
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih h.lapLeft.lapRight
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ⟨C, fun [_] => step hC⟩

theorem mbd (h : Span T) (s t : ℝ) : ∃ C, ∀ [Period], MBd (full s) (full t) T C := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-s) t)
  obtain ⟨C, hC⟩ := h.grow n
  have hs := (le_max_left ..).trans hn.le
  have ht := (le_max_right ..).trans hn.le
  exact ⟨C, fun [_] => MBd.wmono hC (full.mono (by linarith)) (full.mono (by linarith))⟩

theorem smooth [BealsAPI] [HPeriod] (h : Span T) (m : ℝ) : Smooth .base 1 m T := by
  refine Smooth.of_touches (fun l => ⟨fun s => ?_⟩)
  obtain ⟨C, hc⟩ := (h.test l).mbd (s + (m - Touch.steps l)) s
  exact ⟨C, .of_forall hc, Budget.Bound.const _⟩

end Span

end Distant

open Distant

theorem Valid.smooth_distant [BaseAPI] [BealsAPI] [HPeriod]
    {L : Lag (Arr I) (Arr J)} (h : L.Valid) (hc : L.CX) (ho : L.near = 0)
    (m : ℝ) : Smooth .base 1 m (L.spec 0) := by
  let A : Family I J := fun _ => L.far
  have ha : Good A :=
    ⟨fun _ hq hl hr => h.far_plot hq hl hr, by
      obtain ⟨δ, hp, hs⟩ := h.far_supp
      exact ⟨δ, hp, fun hn => hs hn⟩, fun _ q l r => hc q l (.inr r)⟩
  have he : ∀ [Period], L.spec 0 = op A 0 := by
    intro
    have hv : kernel A = L := by
      unfold kernel
      rw [← ho]
    rw [op, hv]
  exact ((Span.atom ha 0).congr he).smooth m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
