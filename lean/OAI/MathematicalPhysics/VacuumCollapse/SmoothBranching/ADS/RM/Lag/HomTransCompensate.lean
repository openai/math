module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransFar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating lag integrals at the wall

For smooth-off-wall data, we would like to differentiate the output
without encountering derivatives across the wall. Near zero lag we
can do this by compensating the output derivative with a multiple of
the lag derivative, using transversality. The resulting vector field
keeps the sample at fixed normal depth near a possible jump.

Here we establish the differentiation formula with a mask: cut out a thin
wall neighborhood, getting smooth inputs and outputs. Then one can
pass to the limit just by dominated convergence (in later files).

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

open scoped Matrix

/-! ## Velocity in frame coordinates -/

def velocity (Y : ℝ → ESU) (s : ℝ) : V 4 :=
  let u := deriv (ESU.incl ∘ Y) s
  vecT u.1 (imQ (mulQ u.2 (Y s).2⁻¹.1))

theorem velocity_shift (a : ℝ) (Y : ℝ → ESU) (s) :
    velocity (ESU.shift a ∘ Y) s = velocity Y s := by
  have he : ESU.incl ∘ (ESU.shift a ∘ Y) = fun s => (ESU.incl ∘ Y) s + (a,0) :=
    funext fun _ => Prod.ext rfl (add_zero _).symm
  simp only [velocity, he, deriv_add_const]
  rfl

theorem vecT_contDiffAt {k} {t : P → ℝ} {v : P → V 3} {x}
    (ht : ContDiffAt ℝ k t x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun x => vecT (t x) (v x)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => simpa only [vecT_succ] using contDiffAt_pi.mp hv i

theorem cd_velocity {Y : P → ℝ → ESU} {x : P} {s}
    (h : StagePlot (fun z : P × ℝ => Y z.1 z.2) (x,s)) :
    ContDiffAt ℝ ∞ (fun y => velocity (Y y) s) x := by
  have hd := cd_derivative (f := fun y => ESU.incl ∘ Y y) h.amb
  exact vecT_contDiffAt hd.fst (imQL.contDiff.contDiffAt.comp _
    (contDiffAt_mulQ hd.snd (h.snd.comp (g := fun y => (y,s))
      (contDiffAt_id.prodMk contDiffAt_const)).inv.val))

private theorem deriv_line (g : ℝ → E) (s) :
    deriv g s = mderiv line g s 1 := by
  rw [mderiv_eq_fderiv, linChart_symm_line]
  rfl

theorem velocity_deriv {Y : ℝ → ESU} {s} {f : ESU → E} (h : StagePlot Y s)
    (hf : CmAt ESU ∞ f (Y s)) :
    HasDerivAt (fun t => f (Y t)) (∑ j, velocity Y s j • Ederiv j f (Y s)) s := by
  have hm : CdAt line ESU 1 Y s :=
    ESU.cdAt_iff_cm_incl.mpr ((cmAt_iff_contDiffAt line).mpr
      (h.amb.of_le (by simp)))
  let w : V 4 := ESU.coframe (Y s) *ᵥ (jac line ESU Y s *ᵥ 1)
  have hw : jac line ESU Y s *ᵥ 1 = ESU.frame (Y s) *ᵥ w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ESU.frame_mul_coframe, Matrix.one_mulVec]
  have hv : velocity Y s = w := by
    simp only [velocity, deriv_line, mderiv_comp (M := line) s ESU.cm_incl.cmAt hm,
      hw, ESU.mderiv_incl_fr]
    rw [S3.mulQ_inv_basis, imQ_packQ, vecT_space]
  have hd : deriv (f ∘ Y) s = ∑ j, velocity Y s j • Ederiv j f (Y s) := by
    rw [deriv_line, mderiv_comp (M := line) s (hf.of_le (by simp)) hm, hw, hv, mderiv_mulVec_fr]
  rw [← hd]
  exact derive (h.post hf)

namespace Compensate

/-! ## Two directions to differentiate in

`some i` for a frame direction of the output, `none` for the lag variable. -/

def step : Drift → ℝ → ℝ → ℝ
  | none, l, s => l+s
  | some _, l, _ => l

variable (d : Drift)

def path (p : ESU) (l : ℝ) (v : Vels) (s : ℝ) : ESU :=
  look (d.act s p) (step d l s) v

def vel (q : S3) (l : ℝ) (v : Vels) : V 4 :=
  velocity (path d (0,q) l v) 0

def diff (A : S3 → ℝ → Vels → E) (q : S3) (l : ℝ) (v : Vels) : E :=
  deriv (fun s => A (d.rot s * q) (step d l s) v) 0

def depth (q : S3) (l : ℝ) (v : Vels) : ℝ := S3.z (spot q l v)

abbrev dz := diff d depth

theorem step_zero (l) : step d l 0 = l := by cases d <;> simp [step]

theorem smooth_step {l s : P → ℝ} {x} (hl : ContDiffAt ℝ ∞ l x)
    (hs : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => step d (l y) (s y)) x := by
  cases d
  · exact hl.add hs
  · exact hl

theorem path_zero (p l v) : path d p l v 0 = look p l v := by
  rw [path, step_zero, Drift.act_zero]

theorem path_plot (p l v) : StagePlot (path d p l v) 0 :=
  (StagePlot.const.drift d contDiffAt_id).look
    (smooth_step d contDiffAt_const contDiffAt_id) .const

theorem fine_depth : Fine depth :=
  fun hq hl hv => (hq.spot hl hv).post (S3.cm_z _)

theorem fine_vel : Fine (vel d) := by
  intro P _ _ x q l v hq hl hv
  apply cd_velocity
  exact ((StagePlot.prod contDiffAt_const (hq.comp contDiffAt_fst)).drift d contDiffAt_snd).look
    (smooth_step d (hl.comp _ contDiffAt_fst) contDiffAt_snd)
    (hv.comp contDiffAt_fst)

variable {A : S3 → ℝ → Vels → E}

theorem fine_diff (h : Fine A) : Fine (diff d A) := by
  intro P _ _ x q l v hq hl hv
  apply cd_derivative
  exact h (((d.plot_rot _).comp contDiffAt_snd).mul (hq.comp contDiffAt_fst))
    (smooth_step d (hl.comp _ contDiffAt_fst) contDiffAt_snd)
    (hv.comp contDiffAt_fst)

theorem path_deriv {f : ESU → E} {p l v} (hf : CmAt ESU ∞ f (look p l v)) :
    HasDerivAt (fun s => f (path d p l v s))
      (∑ j, vel d p.2 l v j • Ederiv j f (look p l v)) 0 := by
  have h := velocity_deriv (f := f) (path_plot d p l v) (by rwa [path_zero])
  have he : path d p l v = ESU.shift p.1 ∘ path d (0,p.2) l v := by
    refine funext fun s => Prod.ext ?_ rfl
    change p.1 + d.time s - step d l s = 0 + d.time s - step d l s + p.1
    abel
  rw [path_zero, he, velocity_shift] at h
  rw [he]
  exact h

theorem rate (h : Fine A) (p : ESU) (l v) :
    HasDerivAt (fun s => A (d.act s p).2 (step d l s) v)
      (diff d A p.2 l v) 0 :=
  derive (h ((d.plot_rot _).mul .const) (smooth_step d contDiffAt_const contDiffAt_id) .const)

theorem depth_rate (p : ESU) (l v) :
    HasDerivAt (fun s => ESU.z (path d p l v s)) (dz d p.2 l v) 0 :=
  rate d fine_depth p l v

theorem dz_far (q l r) : dz d q l (.inr r) = 0 :=
  deriv_const (0 : ℝ) (S3.z r)

theorem diff_supp {δ} (hw : ∀ q l v, ¬ window δ q l v → A q l v = 0)
    {q l v} (h : ¬ window δ q l v) :
    diff d A q l v = 0 := by
  have ht : Tendsto (fun s => (d.rot s * q, step d l s)) (𝓝 0) (𝓝 (q,l)) := by
    simpa only [Drift.rot_zero, one_mul, id_eq, step_zero] using!
      (((d.plot_rot 0).mul (Plot.const (q := q))).continuousAt.prodMk
        (smooth_step d (contDiffAt_const (c := l)) contDiffAt_id).continuousAt).tendsto
  unfold diff
  refine (EventuallyEq.deriv_eq ?_).trans (deriv_const 0 (0 : E))
  filter_upwards [ht.eventually ((isClosed_window δ v).isOpen_compl.mem_nhds h)] with s hs
  exact hw _ _ _ hs

end Compensate

theorem stereo_zero : stereo 0 = 1 := by
  apply Subtype.ext
  change _ = packQ 0 1
  rw [stereo, smul_zero, sph.val_stereo_symm]
  funext i
  cases i using Fin.lastCases with
  | cast i => rw [sph.param_castSucc, packQ_castSucc]; simp
  | last =>
    change _ = (1 : ℝ)
    rw [sph.param_last]
    norm_num [sph.sign, sph.factor]

theorem sample_zero (q v) : sample q 0 v = q := by simp [sample, stereo_zero]

theorem stereo_deriv {v : ℝ → V 3} {w s} (hv : HasDerivAt v w s) (he : v s = 0) :
    HasDerivAt (fun t => (stereo (v t)).1) (packQ w 0) s := by
  have h := (((sph.contDiff_param true 1).differentiable (by simp)
    (0 : V 3)).hasFDerivAt).comp_hasDerivAt_of_eq s
      (hv.const_smul (1/2 : ℝ)) (by simp [he])
  rw [sph.fderiv_param, zero_dotProduct, mul_zero, zero_smul, sub_zero] at h
  have hs : ∀ v : V 3, (Fin.snoc v 0 : V 4) = packQ v 0 := by
    intro v
    funext i
    cases i using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc, packQ_castSucc]
    | last => rw [Fin.snoc_last]; rfl
  rw [hs, ← packQ_smul, smul_smul,
    show sph.factor (0 : V 3) * (1 / 2) = 1 by norm_num [sph.factor],
    one_smul, mul_zero] at h
  exact h

namespace Compensate

/-! ## Choosing compensation by transversality -/

theorem slope (q : S3) (v : V 3) :
    dz none q 0 (.inl v) = S3.xyz q ⬝ᵥ v := by
  let L : V 4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 3).comp (mulQB.flip q.1)
  have hv : HasDerivAt (fun t => -(0+t) • v) (-v) (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).neg.smul_const v)
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (stereo_deriv hv (by simp))
  refine (depth_rate none (0,q) 0 (.inl v)).unique ?_
  simp only [path, Drift.act_none]
  have he : L (packQ (-v) 0) = S3.xyz q ⬝ᵥ v := by
    change reQ (mulQ _ q.1) = imQ q.1 ⬝ᵥ v
    rw [mulQ, reQ_packQ, reQ_packQ, imQ_packQ, zero_mul, neg_dotProduct, zero_sub,
      neg_neg, dotProduct_comm]
  rw [he] at hd
  exact hd

variable {L : Lag E F}

theorem transversal (h : L.Valid) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q l v, L.near q l v ≠ 0 →
      |l| ≤ δ → |depth q l (.inl v)| ≤ δ → δ ≤ |dz none q l (.inl v)| := by
  obtain ⟨r, hr, hr'⟩ := h.transverse
  let g : S3 × ℝ × V 3 → ℝ :=
    fun x => max (|depth x.1 x.2.1 (.inl x.2.2)|) (|dz none x.1 x.2.1 (.inl x.2.2)|)
  have hg : Continuous g :=
    (fine_depth.continuous continuous_fst continuous_snd.fst
      (continuous_inl.comp continuous_snd.snd)).abs.max
    (Fine.continuous (fine_diff none fine_depth) continuous_fst continuous_snd.fst
      (continuous_inl.comp continuous_snd.snd)).abs
  have hc : IsCompact (univ ×ˢ (Icc (-(1/4)) (1/4) ×ˢ {v | slow v}) :
      Set (S3 × ℝ × V 3)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_slow)
  obtain ⟨δ, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg.continuousOn) _ (half_pos hr)
  refine ⟨_, lt_min (half_pos hd) (half_pos hr), ?_⟩
  intro q l v hn hl hy
  obtain ⟨hl₁,hl₂⟩ := le_min_iff.mp hl
  by_contra! hz

  have H : g (q,0,v) < r := by
    obtain ⟨hl',hv⟩ := h.near_supp hn
    have hb : g (q,l,v) ≤ r/2 := (max_le hy hz.le).trans (min_le_right ..)
    have hlt := hl₁.trans_lt (half_lt_self hd)
    have ha := hd' (q,0,v) ⟨trivial, by norm_num, hv⟩
      (q,l,v) ⟨trivial, abs_le.mp hl', hv⟩
      (by simpa [Prod.dist_eq, hd] using hlt)
    rw [Real.dist_eq] at ha
    linarith only [(abs_lt.mp ha).2, hb]
  change max (|S3.z (sample q 0 v)|) (|dz none q 0 (.inl v)|) < r at H
  rw [slope, sample_zero, max_lt_iff] at H
  exact hn (hr' q l v H.1 (hl₂.trans_lt (half_lt_self hr)) H.2)

end Compensate

/-- A smooth function to mask out depths near zero. -/
def hide (δ t : ℝ) := Real.smoothTransition (t ^ 2 / (δ ^ 2 / 2) - 1)

namespace hide

private theorem smooth_arg (δ : ℝ) :
    ContDiff ℝ ∞ (fun t => t ^ 2 / (δ ^ 2 / 2) - 1) :=
  ((contDiff_id.pow 2).div_const _).sub contDiff_const

theorem smooth (δ) : ContDiff ℝ ∞ (hide δ) :=
  Real.smoothTransition.contDiff.comp (smooth_arg δ)

theorem vanishes (δ) : hide δ =ᶠ[𝓝 0] 0 := by
  have h0 : (0:ℝ) ^ 2 / (δ ^ 2 / 2) - 1 < 0 := by norm_num
  filter_upwards [(smooth_arg δ).continuous.continuousAt.eventually
    (gt_mem_nhds h0)] with x hx
  exact Real.smoothTransition.zero_of_nonpos hx.le

theorem one {δ t} (hd : 0 < δ) (ht : δ ≤ |t|) : hide δ t = 1 := by
  refine Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    ((le_div_iff₀ (by positivity)).mpr ?_))
  nlinarith only [pow_le_pow_left₀ hd.le ht 2, sq_abs t]

theorem bound (δ t) : hide δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_out {δ t} (hd : 0 < δ) (ht : δ < |t|) : deriv (hide δ) t = 0 := by
  refine (EventuallyEq.deriv_eq ?_).trans (deriv_const t (1:ℝ))
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with x hx
  exact one hd hx.le

theorem ratio (δ) : ContDiff ℝ ∞ (fun x => hide δ x / x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [vanishes δ] with x hx
    rw [show hide δ x = 0 from hx, zero_div]
  · exact (smooth δ).contDiffAt.div contDiffAt_id hx

end hide

namespace Compensate

abbrev Scalar := S3 → ℝ → Vels → ℝ

structure Compatible (L : Lag E F) (i : Fin 4) (B : Scalar) (δ : ℝ) : Prop where
  fine : Fine B
  near {q l v} : L.amp q l v ≠ 0 → |depth q l v| ≤ δ →
    dz (some i) q l v + B q l v * dz none q l v = 0

variable {L : Lag E F}

theorem choose [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : L.Valid) (i) :
    ∃ K : Lag E F, K.Valid ∧ (∀ {f}, Tame f → L.act f = K.act f) ∧
      ∃ δ, 0 < δ ∧ ∃ B, Compatible K i B δ := by
  obtain ⟨δ, hd, ht⟩ := transversal h

  let χ := fun l => 1 - hide δ l
  have hc : ContDiff ℝ ∞ χ := contDiff_const.sub (hide.smooth δ)
  have h0 : χ =ᶠ[𝓝 0] 1 := (hide.vanishes δ).mono fun l hl =>
    sub_eq_self.mpr hl
  obtain ⟨K, hK, hn, he⟩ := h.trim_act hc h0
  refine ⟨K, hK, he, δ, hd, fun q l v =>
    -dz (some i) q l v * (hide δ (dz none q l v) / dz none q l v), ?_, ?_⟩
  · exact fun hq hl hv => (fine_diff _ fine_depth hq hl hv).neg.mul
      ((hide.ratio δ).contDiffAt.comp _ (fine_diff _ fine_depth hq hl hv))
  · rintro q l (v|r) ha hy
    · change K.near q l v ≠ 0 at ha
      rw [hn, short_near] at ha
      obtain ⟨hχ,hL⟩ := smul_ne_zero_iff.mp ha
      have hl : |l| ≤ δ := le_of_not_gt fun hg =>
        hχ (sub_eq_zero.mpr (hide.one hd hg.le).symm)
      have hb := ht q l v hL hl hy
      rw [hide.one hd hb, mul_assoc, div_mul_cancel₀ _ (abs_pos.mp (hd.trans_le hb)),
        mul_one, add_neg_cancel]
    · rw [dz_far]; simp

/-! ## New kernels after differentiation -/

variable (L) (d : Drift)

def tint (B : Scalar) : Lag E F :=
  ofAmp fun q l v => B q l v • L.amp q l v

def lower : Lag E F := ofAmp (diff d L.amp)

def higher (j : Fin 4) : Lag E F :=
  tint L fun q l v => vel d q l v j

def spike : Lag E F := tint L (dz d)

def endpoint (q : S3) : E →L[ℝ] F := ∫ v, L.amp q 0 v ∂vVol

variable {L}

theorem tint_valid (h : L.Valid) {B : Scalar} (hb : Fine B) :
    (tint L B).Valid := by
  obtain ⟨δ,hd,hw⟩ := h.windowed
  refine valid_ofAmp (fun hq hl hv => (hb hq hl hv).smul (h.fine hq hl hv)) hd ?_
  exact fun _ _ _ ha => hw _ _ _ (smul_ne_zero_iff.mp ha).2

theorem lower_valid (h : L.Valid) : (lower L d).Valid := by
  obtain ⟨δ,hd,hw⟩ := h.windowed
  refine valid_ofAmp (fine_diff d h.fine) hd ?_
  intro q l v hn
  by_contra hb
  exact hn (diff_supp d (fun q l v => not_imp_comm.mp (hw q l v)) hb)

theorem higher_valid (h : L.Valid) (j) : (higher L d j).Valid :=
  tint_valid h fun hq hl hv => contDiffAt_pi.mp (fine_vel d hq hl hv) j

theorem spike_valid (h : L.Valid) : (spike L d).Valid :=
  tint_valid h (fine_diff d fine_depth)

theorem endpoint_smooth (h : L.Valid) : Cm S3 ∞ (endpoint L) := by
  refine fun q => cmAt_iff_spatial.mpr (leibniz_vel ?_).smooth
  exact fun v => h.fine (Plot.decode q contDiffAt_fst rfl) contDiffAt_const
    (Vels.Smooth.decode v contDiffAt_snd rfl)

end Compensate

/-! ## Masked fields -/

def Clear (f : ESU → E) : Prop :=
  ∀ ⦃p⦄, ESU.z p ≠ 0 → CmAt ESU ∞ f p

def masked (δ : ℝ) (f : ESU → E) (p : ESU) : E :=
  hide δ (ESU.z p) • f p

def spiked (δ : ℝ) (f : ESU → E) (p : ESU) : E :=
  deriv (hide δ) (ESU.z p) • f p

variable {f : ESU → E}

namespace Clear

theorem derivative (hf : Clear f) (i) : Clear (Ederiv i f) :=
  fun _ hp => (hf hp).Ederiv i

theorem wall {p} (hp : ESU.z p = 0) : Tendsto ESU.z (𝓝 p) (𝓝 0) :=
  hp ▸ (ESU.cm_z (k := ∞) p).continuousAt

theorem masked_wall {p} (hp : ESU.z p = 0) (δ) :
    masked δ f =ᶠ[𝓝 p] 0 := by
  filter_upwards [(wall hp).eventually (hide.vanishes δ)] with x hx
  rw [Lag.masked, show hide δ _ = 0 from hx, zero_smul]; rfl

theorem cm_masked (hf : Clear f) (δ) : Cm ESU ∞ (masked δ f) := by
  intro p
  by_cases hp : ESU.z p = 0
  · exact cmAt_const.congr_of_eventuallyEq (masked_wall hp δ)
  · exact ((ESU.cm_z p).postcomp (hide.smooth δ).contDiffAt).smul (hf hp)

theorem tame (hf : Clear f) (δ) : Tame (masked δ f) :=
  .of_continuous (hf.cm_masked δ).continuous

theorem spiked_wall {p} (hp : ESU.z p = 0) (δ) :
    spiked δ f =ᶠ[𝓝 p] 0 := by
  filter_upwards [(wall hp).eventually (hide.vanishes δ).deriv] with x hx
  rw [Lag.spiked, hx, deriv_zero, Pi.zero_apply, zero_smul]; rfl

theorem tame_spiked (hf : Clear f) (δ) : Tame (spiked δ f) := by
  refine .of_continuous (Cm.continuous (M := ESU) (k := ∞) fun p => ?_)
  by_cases hp : ESU.z p = 0
  · exact cmAt_const.congr_of_eventuallyEq (spiked_wall hp δ)
  · exact ((ESU.cm_z p).postcomp (ContDiff.deriv' (by simpa using hide.smooth δ)).contDiffAt).smul
      (hf hp)

end Clear

namespace Compensate

/-! ## Derivative of the integrand -/

variable {L : Lag E F} (d : Drift) (δ : ℝ)

theorem path_mask (hf : Clear f) (p l v) :
    HasDerivAt (fun s => masked δ f (path d p l v s))
      ((∑ j, vel d p.2 l v j • masked δ (Ederiv j f) (look p l v)) +
       dz d p.2 l v • spiked δ f (look p l v)) 0 := by
  by_cases hp : ESU.z (look p l v) = 0
  · have hm (g : ESU → E) : masked δ g (look p l v) = 0 :=
      (Clear.masked_wall hp δ).self_of_nhds
    simp only [hm, smul_zero, Finset.sum_const_zero, zero_add,
      show spiked δ f (look p l v) = 0 from (Clear.spiked_wall hp δ).self_of_nhds]
    refine (hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq ?_
    have ht := (path_plot d p l v).continuousAt.tendsto
    rw [path_zero] at ht
    exact ht.eventually (Clear.masked_wall hp δ)
  have h := ((derive (hide.smooth δ).contDiffAt).comp 0
    (depth_rate d p l v)).smul (path_deriv d (hf hp))
  simp only [Function.comp_apply, path_zero, Finset.smul_sum, mul_smul] at h
  simp_rw [smul_comm (hide δ _), smul_comm (deriv (hide δ) _)] at h
  exact h

def terms (L : Lag E F) (f : ESU → E) (p : ESU) (z : ℝ × Vels) : F :=
  (lower L d).integrand (masked δ f) p z +
    (∑ j, (higher L d j).integrand (masked δ (Ederiv j f)) p z) +
    (spike L d).integrand (spiked δ f) p z

theorem integrand_deriv (h : L.Valid) (hf : Clear f) (p l v) :
    HasDerivAt (fun s => L.integrand (masked δ f) (d.act s p) (step d l s,v))
      (terms d δ L f p (l,v)) 0 := by
  have hd := (rate d h.fine p l v).clm_apply (path_mask d δ hf p l v)
  simp only [path_zero, Drift.act_zero, step_zero, map_add, map_sum, map_smul] at hd
  unfold terms
  rw [add_assoc]
  simp only [integrand, lower, higher, spike, tint, ofAmp_amp, smul_apply]
  exact hd

theorem terms_integral (h : L.Valid) (hf : Clear f) (p) :
    Integrable (terms d δ L f p) boxVol ∧
      (∫ z, terms d δ L f p z ∂boxVol) =
        (lower L d).act (masked δ f) p +
          (∑ j, (higher L d j).act (masked δ (Ederiv j f)) p) +
          (spike L d).act (spiked δ f) p := by
  have a := (lower_valid d h).integrable (hf.tame δ) p
  have b j := (higher_valid d h j).integrable ((hf.derivative j).tame δ) p
  have c := (spike_valid d h).integrable (hf.tame_spiked δ) p
  have s := integrable_finsetSum Finset.univ (fun j _ => b j)
  refine ⟨(a.add s).add c, ?_⟩

  unfold terms
  rw [integral_add ?_ c, integral_add a s,
    integral_finsetSum _ (fun j _ => b j),
    (lower_valid d h).act_integral (hf.tame δ),
    (spike_valid d h).act_integral (hf.tame_spiked δ)]
  simp_rw [fun j => (higher_valid d h j).act_integral ((hf.derivative j).tame δ) p]

  exact a.add s

theorem differentiate (h : L.Valid) (hf : Cm ESU ∞ f) {i p}
    (g : ℝ × Vels → F)
    (hg : ∀ l v, HasDerivAt
      (fun s => L.integrand f (Drift.act (some i) s p) (l,v)) (g (l,v)) 0) :
    Ederiv i (L.act f) p = ∫ z, g z ∂boxVol := by
  apply (Drift.flow ((h.cm_act hf p).of_le (by simp)) i).unique
  simp only [h.act_integral (.of_continuous hf.continuous)]
  exact (h.leibniz_integrand hf (StagePlot.const.drift _ contDiffAt_id)).derivative
    (fun z => hg z.1 z.2)

theorem output (h : L.Valid) (hf : Clear f) (i p) :
    Ederiv i (L.act (masked δ f)) p = ∫ z, terms (some i) δ L f p z ∂boxVol :=
  differentiate h (hf.cm_masked δ) _ (integrand_deriv (some i) δ h hf p)

theorem lag [CompleteSpace F] (h : L.Valid) (hf : Clear f) (p) :
    (∫ z, terms none δ L f p z ∂boxVol) = -endpoint L p.2 (masked δ f p) := by
  have ha := (terms_integral none δ h hf p).1
  have hv : Integrable (L.amp p.2 0) vVol :=
    carried_vel.integrable (.of_continuous
      (h.continuous_amp continuous_const continuous_const continuous_id))
  rw [integral_prod_symm _ ha, endpoint, ContinuousLinearMap.integral_apply hv,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha.prod_left_ae] with v hi
  have hd (l) : HasDerivAt (fun x => L.integrand (masked δ f) p (x,v))
      (terms none δ L f p (l,v)) l := by
    have h' := integrand_deriv none δ h hf p l v
    simp only [step, Drift.act_none] at h'
    rw [show (0 : ℝ) = l-l by simp] at h'
    simpa using h'.comp_sub_const l l
  have hle : (0 : ℝ) ≤ 1/2 := by norm_num
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => hd l)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hi)
  rw [intervalIntegral.integral_of_le hle] at he
  apply he.trans
  have hz : L.amp p.2 (1/2) v = 0 := by
    by_contra hn
    have := (h.amp_supp hn).1
    norm_num at this
  simp only [integrand, hz]
  cases v with
  | inl v => simp [look, spot, sample_zero]

  | inr r =>
    have hz : L.amp p.2 0 (.inr r) = 0 := by
      obtain ⟨_, hd, he⟩ := h.far_supp
      by_contra hn
      exact hd.not_ge (he hn).1
    simp [hz]

/-! ## Compensated differentiation formula -/

variable {B : Scalar} {i : Fin 4} {δ ε : ℝ}

theorem cancel (h : L.Valid) (hb : Compatible L i B δ) (hf : Clear f)
    (he : 0 < ε) (hed : ε ≤ δ) (p) :
    (spike L (some i)).act (spiked ε f) p +
    (spike (tint L B) none).act (spiked ε f) p = 0 := by
  have h₁ := spike_valid (some i) h
  have h₂ := spike_valid none (tint_valid h hb.fine)
  have ht := hf.tame_spiked ε
  rw [h₁.act_integral ht, h₂.act_integral ht,
    ← integral_add (h₁.integrable ht p) (h₂.integrable ht p)]
  refine (integral_congr_ae (.of_forall ?_)).trans (integral_zero _ _)
  rintro ⟨l,v⟩
  simp only [integrand, spike, tint, ofAmp_amp, smul_apply]
  rw [smul_smul, mul_comm _ (B _ _ _), ← add_smul]
  by_cases ha : L.amp p.2 l v = 0
  · simp [ha]
  by_cases hy : |depth p.2 l v| ≤ δ
  · rw [hb.near ha hy, zero_smul]
  · have ht : ε < |ESU.z (look p l v)| := hed.trans_lt (not_le.mp hy)
    rw [spiked, hide.deriv_out he ht, zero_smul, map_zero, smul_zero]

end Compensate

open Compensate

namespace Valid

variable {L : Lag E F}

/-- Output derivative as new lag integrals and a pointwise endpoint term.
On both sides we insert a mask in each integrand (also in the endpoint term),
so differentiated outputs in this statement are globally smooth. -/
theorem compensate [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : L.Valid) (i) :
    ∃ (K : Lag E F) (R : Fin 4 → Lag E F) (A : S3 → E →L[ℝ] F),
      K.Valid ∧ (∀ j, (R j).Valid) ∧ Cm S3 ∞ A ∧
      ∀ᶠ ε in 𝓝[>] 0, ∀ {f}, Clear f → ∀ p,
        Ederiv i (L.act (masked ε f)) p =
          K.act (masked ε f) p +
          (∑ j, (R j).act (masked ε (Ederiv j f)) p) +
          A p.2 (masked ε f p) := by
  obtain ⟨M, hm, heq, δ, hd, B, hb⟩ := Compensate.choose h i
  have hn := tint_valid hm hb.fine
  refine ⟨_, _, _, (lower_valid (some i) hm).plus_ok (lower_valid none hn),
    fun j => (higher_valid (some i) hm j).plus_ok (higher_valid none hn j),
    endpoint_smooth hn, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hd] with ε he f hf p
  rw [heq (hf.tame ε), output ε hm hf, (terms_integral _ ε hm hf p).2,
    (lower_valid _ hm).plus_act (lower_valid _ hn) (hf.tame ε)]
  simp only [fun j => (higher_valid (some i) hm j).plus_act
    (higher_valid none hn j) ((hf.derivative j).tame ε), Finset.sum_add_distrib]

  rw [eq_neg_of_add_eq_zero_left (cancel hm hb hf he.1 he.2 p),
    neg_eq_iff_eq_neg.mp (lag ε hn hf p).symm,
    (terms_integral none ε hn hf p).2]
  abel

private theorem path_time (hf : Clear f) (ε p) :
    HasDerivAt (fun s => masked ε f (ESU.shift s p))
      (masked ε (Ederiv 0 f) p) 0 := by
  change HasDerivAt (fun s => hide ε (ESU.z p) • f (ESU.shift s p))
    (hide ε (ESU.z p) • _) 0
  by_cases hp : ESU.z p = 0
  · have hz : hide ε (ESU.z p) = 0 := hp.symm ▸ (hide.vanishes ε).self_of_nhds
    simp only [hz, zero_smul]
    exact hasDerivAt_const _ _
  · have h := Drift.flow ((hf hp).of_le (by simp)) 0
    simp_rw [Drift.act_time] at h
    exact h.const_smul _

theorem masked_time (h : L.Valid) (hf : Clear f) (ε p) :
    Ederiv 0 (L.act (masked ε f)) p = L.act (masked ε (Ederiv 0 f)) p := by
  rw [h.act_integral ((hf.derivative _).tame ε)]
  apply differentiate h (hf.cm_masked ε)
  intro l v
  have he (s) : Drift.act (some 0) s p = ESU.shift s p := Drift.act_time s p
  simp only [integrand, he, look_shift]
  exact (L.amp p.2 l v).hasFDerivAt.comp_hasDerivAt 0 (path_time hf ε (look p l v))

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
