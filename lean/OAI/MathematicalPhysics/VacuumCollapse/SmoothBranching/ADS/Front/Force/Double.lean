module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Soot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIClip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Doubling

Combine the two estimates of ADS Ysetup (the decomposition of
the incoming force). The analytic pulse has either a cheap
conormal estimate or an extra inverse derivative in the
projected action system. Here we exploit both by coding both
summands into an order −1 representation.

Providers of `Lit` and `Worthy`. For the soft/drive decomposition
which comes later we'll use `hotAt` for the sharply localized pulse
term, `ashAt` for its smoother outer part, and `calmAt` for the rest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Ultra Micro RM Years Action MeasureTheory Set Filter
open scoped Real ContDiff Topology Years.TimePrice FastInstances FastInstances.Normed

variable {I J : Type}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cm_of_apply [FiniteDimensional ℝ E] {f : ESU → E →L[ℝ] F}
    (h : ∀ x, Cm ESU ∞ (fun p => f p x)) :
    Cm ESU ∞ f := by
  refine fun p => ⟨fun q hp => ?_⟩
  let e := ESU.chart q
  have g : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
    apply contDiffOn_clm_apply.mpr
    intro x z hz
    have r := (h x (e.symm z)).chart_at (a := q) (e.map_target hz)
    rw [e.right_inv hz] at r
    exact r.contDiffWithinAt
  exact (g.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).contDiffWithinAt

end

lemma cyl_mem [Period] {E : Type} [NormedAddCommGroup E]
    {f : ESU → E} (h : Continuous f) : MemLp f 2 cylVol := by
  obtain ⟨C,b⟩ := (isCompact_Icc (a := 0) (b := Period.len)).prod isCompact_univ
      |>.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable C (body_ae.mono fun p u => b p ⟨u.1, trivial⟩)

open CEFE

section
variable [ErrorAPI] [ReflectionAPI]

def toSide : Bool → S3 → Phase →L[ℝ] Phase
  | false, _ => 1
  | true, q => ((ReflectionAPI.viaPhase_unit .wall).lin q).mk'.toContinuousLinearMap

omit [ErrorAPI] in
lemma toSide_cm (a) : Cm ESU ∞ (fun p => toSide a p.2) := by
  cases a
  · exact cm_const
  · exact cm_of_apply (fun x => ((ReflectionAPI.viaPhase_unit .wall).smooth x).comp
      (cd_snd S3.reg))

variable [Fintype I]

def loom (π' : Phase →ₗ[ℝ] Arr I) : Loom Res (Arr I) where
  run a p := π'.toContinuousLinearMap.comp ((toSide a p.2).comp
    (ErrorAPI.pushError_lin (pane a p)).mk'.toContinuousLinearMap)
  cm a := cm_of_apply fun _ =>
    ((toSide_cm a).clm_apply (((I₀_cm.comp (cd_pane a)).prodMk cm_const).postcomp
      ErrorAPI.pushError_smooth)).postcomp π'.toContinuousLinearMap.contDiff

variable [Request] [Design] [Scene]

lemma loom_weave [UIdx] (π' : Phase →ₗ[ℝ] Arr I) (g : ESU → Res) :
    (fun p => π' (doubledError (wind g) p)) = (loom π').weave g := by
  funext p
  unfold doubledError doublePhase Reflection.doubled Loom.weave
  change _ = (loom π').side (face p) g (winding p)
  unfold face
  split <;> rfl

def fullLoom := loom (Pack.enc Pack.phase)

def connLoom := loom (Pack.enc Pack.packA ∘ₗ LinearMap.fst ..)

lemma clip_weave [RawKit] [UIdx] (g : ESU → Res) :
    clipError (wind g) = projectPhase† (coeff (fullLoom.weave g)) := by
  rw [clipError_eq, Pack.cf_def, loom_weave]
  rfl

lemma conn_weave [UIdx] (g : ESU → Res) :
    errorA (wind g) = coeff (connLoom.weave g) := by
  rw [connLoom, ← loom_weave]
  rw [errorA, Pack.cf_def]
  rfl

variable [RawKit]

lemma clip_add [UIdx] (g h : ESU → Res) :
    clipError (wind (g + h)) = clipError (wind g) + clipError (wind h) := by
  rw [clip_weave, clip_weave, clip_weave, ← map_add, ← map_add]
  congr 2
  funext p
  exact map_add (fullLoom.run _ _) _ _

lemma clip_zero [UIdx] :
    clipError (wind 0) = 0 := by
  simpa using clip_add 0 0

lemma clip_sub [UIdx] (g h : ESU → Res) :
    clipError (wind (g - h)) = clipError (wind g) - clipError (wind h) := by
  rw [eq_sub_iff_add_eq, ← clip_add, sub_add_cancel]

variable [Sparse] [ExtractionCost] [RoughAPI]
  {g : Hy (ESU → Res)} {s : Hy Slide}

lemma Petal.soot {c : Budget} {A : Hy ℝ} (h : Petal c A g) :
    Soot c A (clipError (wind g)) := by
  simp only [clip_weave]
  exact .gen (h.still _) ExtractionCost.phase_smooth.dag

lemma Sharp.soot {k} (h : Sharp s k g) : Soot tone m (clipError (wind (outerPart g))) :=
  h.outer.soot

variable [BaseAPI]

lemma Sharp.bell [SpectralAPI] (h : Sharp s 0 g) :
    Ember tone (clipError (wind (innerPart g))) := by
  simp only [clip_weave]
  apply Ember.smooth _ ExtractionCost.phase_smooth.dag
  apply (((h.inner fullLoom false).ember le_rfl).add
    ((h.inner fullLoom true).ember le_rfl)).congr
  exact (weave_inner ..).mono fun e => by rw [e, map_add]

omit [BaseAPI] in
lemma Sharp.conn [ClipAPI] (h : Sharp s 1 g)
    (z : Ev (∀ p, (g p).F = 0)) :
    Ember tone (clipError (wind (innerPart g))) := by
  have k (a) := Ember.gen (h.inner connLoom a) ExtractionCost.conn_smooth.dag
  apply ((k false).add (k true)).congr
  filter_upwards [clear_ev,h.time,h.inner_cm,z,weave_inner connLoom g] with _ q t c u e
  have r : Early (innerPart g) := fun p hp => by
    rw [innerPart, t p (fun h => hp (launch_early h)), smul_zero]
  have m := r.clean q c
  rw [ClipAPI.clip_conn, conn_weave, e, map_add, map_add]
  · exact (cyl_mem m.cm.continuous).restrict _
  · intro p _
    change _ • (g _).F = _
    rw [u, smul_zero]

section
omit [RawKit] [Sparse] [ExtractionCost] [ErrorAPI] [ReflectionAPI] [RoughAPI] [BaseAPI]
open ContinuousLinearMap

def takeF : Res →L[ℝ] Two TAlg := (fst ..).comp (snd ..)

def putF : Two TAlg →L[ℝ] Res := ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 1 0)

lemma Sharp.map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Hy (ESU → E)} {k} (h : Sharp s k g) (L : E →L[ℝ] F) :
    Sharp s k (L ∘ g) where
  small := h.small
  cm := h.cm.mono fun c => c.postcomp L.contDiff
  time := h.time.mono fun t p hp => by rw [Function.comp_apply,t p hp,map_zero]
  band := ⟨fun _ x => (h.band.off _ x).map L, fun _ _ _ x => (h.band.sharp _ _ _ x).map L,
    fun _ _ _ x => (h.band.coarse _ _ _ x).map L⟩

end

lemma Sharp.fire [ClipAPI] [SpectralAPI] (h : Sharp s 1 g)
    (hF : Strip.Band univ s 0 (fun p => (g p).F)) :
    Ember tone (clipError (wind (innerPart g))) := by
  let K := 1 - putF.comp takeF
  have x : Sharp s 0 (takeF ∘ g) := { h.map takeF with band := hF }
  have z : Ev (∀ p, ((K ∘ g) p).F = 0) := .of_forall fun p => sub_self _
  apply (((h.map K).conn z).add (x.map putF).bell).congr
  refine .of_forall ?_
  intro
  rw [← clip_add]
  congr 2
  funext p
  change _ • (g p - putF (takeF (g p))) + _ • putF (takeF (g p)) = _
  rw [smul_sub, sub_add_cancel]
  rfl

end

/-! ## Applying the doubling estimates to the strip -/

section

open Action.Strip
variable [Request] [Design] [Scene] [Dial] [Fleet] [Seed] [Stage] [Voyage]

section
variable [UIdx] [RawKit]

def heart (w : Control) := innerPart (pu w)

def hotAt (w : Control) := clipError (wind (heart w))

def ashAt (w : Control) := clipError (wind (outerPart (pu w)))

def calmAt (w : Control) := clipError (wind (sm w))

lemma current : incomingAt = fun w => clipError (wind (head (seed w))) := by
  unfold incomingAt headError wind Function.comp winding
  rfl

variable [ErrorAPI] [ReflectionAPI]

lemma share (w : Control) :
    incomingAt w = hotAt w + ashAt w + calmAt w := by
  rw [hotAt, heart, ashAt, calmAt, ← clip_add, core_split, ← clip_add, pu, sub_add_cancel]
  rw [current]

lemma hot_zero {w : Control} (h : seed w = calm w) : hotAt w = 0 := by
  have z : heart w = 0 := by
    rw [heart, pu,h,sm,sub_self]
    exact funext fun _ => smul_zero _
  rw [hotAt,z,clip_zero]

end

section
variable [Sparse] [Ribbon]
  {w : Hy Control}

omit [Sparse] in
lemma tail (hw : Ev (w ∈ controlSet)) : Ev (Tail w) :=
  (Ribbon.tail.and hw).mono fun g => g.1 _ g.2

lemma pu_sharp (hw : Ev (w ∈ controlSet)) :
    Sharp (slide w) 1 (pu w) where
  small x := ((Ribbon.folds hw).slip x.1 x.2).mono_budget Force.Cost.haze_faint
  cm := (tail hw).mono Tail.pulse
  time := (tail hw).mono fun h p hp => (h.support p hp).2
  band := (Ribbon.folds hw).pulse_head

omit [Sparse] in
lemma sm_petal (hw : Ev (w ∈ controlSet)) : Petal rope m (sm w) :=
  Petal.global ((tail hw).mono Tail.smooth)
    ((tail hw).mono fun h p hp => (h.support p (fun z => hp (launch_early z))).1)
    (Ribbon.folds hw).smooth_head

variable [RawKit] [ErrorAPI] [ReflectionAPI] [ExtractionCost] [RoughAPI]

lemma ash_soot (hw : Ev (w ∈ controlSet)) :
    Soot tone m (ashAt w) :=
  (pu_sharp hw).soot

lemma calm_soot (hw : Ev (w ∈ controlSet)) :
    Soot rope m (calmAt w) :=
  (sm_petal hw).soot

lemma hot_ember [ClipAPI] [BaseAPI] [SpectralAPI] (hw : Ev (w ∈ controlSet)) :
    Ember tone (hotAt w) :=
  (pu_sharp hw).fire (Ribbon.folds hw).bell

end

end

/-! ## Continuity

Use clip's L² bound to avoid any derivative issues across the wall.
Higher temporal costs are already uniform by the two estimates, so interpolate.
-/
lemma better_cont [Period] {T : Type} [TopologicalSpace T] {s : Set T}
    {f : T → CField I} {C : ℝ}
    (h : WContinuousOn 1 f s) (b : ∀ t ∈ s, Ball (temp 2) (f t) C) :
    WContinuousOn (temp 1) f s := by
  intro t ht
  refine .of_bound ((b t ht).wmono (temp.mono (by norm_num))).fits
    (b := fun t' => √(wnorm 1 (f t' - f t)) * √(C+C)) ?_ ?_
  · simpa using (h t ht).norm_sub.sqrt.mul_const (√(C+C))
  filter_upwards [eventually_mem_nhdsWithin] with t' ht'
  have a := ((h.fits ht').sub (h.fits ht)).self
  have u := a.interp ((b _ ht').sub (b _ ht)) (θ := 1/2) ⟨by norm_num,by norm_num⟩
  rw [show (1:ℝ)-1/2 = 1/2 from by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at u
  have mix (w : SobWt (CIdx × I)) : Wt.mix 1 (w 2) (1/2) = w 1 := by
    ext i
    change (1:ℝ) ^ (_ : ℝ) * ((w.freq i)^ (2:ℝ)) ^ (1/2:ℝ) = _
    rw [Real.one_rpow, one_mul, ← Real.rpow_mul (w.freq_pos i).le, show (2:ℝ) * (1/2) = 1 by norm_num]
    rfl
  rwa [mix] at u

lemma together {T X E : Type} [TopologicalSpace T] [TopologicalSpace X]
    [NormedAddCommGroup E] {s : Set T} {t : T} (ht : t ∈ s) {D : Set X}
    (hd : IsCompact D) {f : T → X → E}
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ D)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[s] t, ∀ x ∈ D, ‖f u x - f t x‖ ≤ ε := by
  have := isCompact_iff_compactSpace.mp hd
  let F : C(s × D, E) :=
    ⟨fun p => f p.1 p.2, h.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.2,p.2.2⟩)⟩
  rw [← map_nhds_subtype_val (⟨t,ht⟩ : s), eventually_map]
  filter_upwards [F.curry.continuous.continuousAt.eventually
    (Metric.ball_mem_nhds (F.curry ⟨t,ht⟩) he)] with u hu x hx
  rw [dist_eq_norm] at hu
  exact (ContinuousMap.norm_coe_le_norm _ ⟨x,hx⟩).trans hu.le

section
variable [Request] [Design] [Scene] [Dial]

lemma better_family {f : Hy (Control → CField I)}
    (h : Ev (WContinuousOn 1 f controlSet))
    (b : ∀ t : Hy Control, Ev (t ∈ controlSet) → OBall coarse (temp 2) (f t) 1) :
    Ev (WContinuousOn (temp 1) f controlSet) := by
  have k : Ev (∀ t ∈ controlSet, Fits (temp 2) (f t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (b t ht).fits
  obtain ⟨C,_,_,u⟩ := coarse.uniform (· ∈ controlSet) (fun t => wnorm (temp 2) (f t))
    (fun _ => 1) (fun t ht => by
      obtain ⟨B,hb,g⟩ := b t ht
      have z := hb.mono fun a => And.intro (wnorm_nonneg (temp 2) (f t)) a.wnorm_le
      ugrow [z,g])
  filter_upwards [h,k,u] with _ c m g
  exact better_cont c (fun t ht =>
    (m t ht).self.mono ((le_abs_self _).trans (g t ht)))

section
variable [UIdx]

section
omit [Dial]
def patch := (launch ×ˢ (S3.z ⁻¹' Ici 0))

lemma patch_compact : IsCompact patch :=
  isCompact_Icc.prod (isClosed_Ici.preimage (S3.cm_z (k := 0)).continuous).isCompact

structure Warm (g : ESU → Res) : Prop where
  cm : Cm ESU ∞ g
  short : ∀ p, p.1 ∉ launch → g p = 0

lemma Warm.clean {g} (h : Warm g) (c : Clear) : Clean (wind g) :=
  Early.clean (fun _ hp => h.short _ (fun j => hp (launch_early j))) c h.cm

end

def Joined (f : Control → ESU → Res) :=
  ∀ t ∈ controlSet, ContinuousOn (Function.uncurry (fun u => f u - f t))
    (controlSet ×ˢ patch)

lemma Joined.clip [RawKit] [ClipAPI] {f}
    (h : Joined f) (k : ∀ t ∈ controlSet, Warm (f t)) (c : Clear) :
    WContinuousOn 1 (fun t => clipError (wind (f t))) controlSet := by
  let μ := cylVol.restrict ESU.half
  have m t ht : MemLp (wind (f t)) 2 μ :=
    (cyl_mem ((k t ht).clean c).cm.continuous).restrict _
  obtain ⟨C,b⟩ := ClipAPI.bound
  refine fun t ht => ⟨ClipAPI.fits (m t ht), fun ε hε => ?_⟩
  obtain ⟨δ,d,q⟩ : ∃ δ : ℝ, 0 < δ ∧ |C| * (√(μ.real univ) * δ) ≤ ε :=
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and ((continuous_const.mul
      (continuous_const.mul continuous_id')).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa using hε)))).exists
  filter_upwards [together ht patch_compact (h t ht) d, eventually_mem_nhdsWithin]
    with u hu ut
  rw [← ClipAPI.sub (m u ut) (m t ht)]
  have x := (m u ut).sub (m t ht)
  refine (ClipAPI.fits x).self.mono ((b x).trans ((mul_le_mul (le_abs_self _)
    (lp_patch .univ (by finiteness) d.le ?_) lpNorm_nonneg (abs_nonneg _)).trans q))
  filter_upwards [ae_restrict_mem (z_cont.measurable measurableSet_Ici)] with p hp
  · refine ⟨?_,by simp⟩
    let a := winding p
    change ‖f u a - f t a‖ ≤ δ
    by_cases y : a.1 ∈ launch
    · simpa using hu a ⟨y,hp⟩
    · rw [(k _ ut).short _ y,(k _ ht).short _ y, sub_zero,norm_zero]; exact d.le

open Action.Strip
variable [Fleet] [Voyage] [Stage]

omit [Fleet] [Voyage] [Stage] in
lemma on_patch {f : Control → ESU → Res} (h : Strip.Join f) :
    ContinuousOn (fun p => f p.1 p.2) (controlSet ×ˢ patch) :=
  (h []).mono fun p g =>
    ⟨g.1,g.2.1.2.trans (time_mono.monotone (by norm_num)),g.2.2⟩

omit [Fleet] [Voyage] in
lemma head_join {f} (h : Strip.Family f) : Joined (fun t => head (f t)) := by
  unfold head
  suffices hh : ∀ (F : Control → ESU → Res) (p : ESU → Res),
      ContinuousOn (fun q => F q.1 q.2) (controlSet ×ˢ patch) →
      Joined (fun t x => gate x.1 • (F t x - p x)) from hh (Action.residual ∘ f) _ (on_patch h.residual)
  intro F p k t ht
  have g : Continuous gate := Real.smoothTransition.continuous.comp
    ((continuous_const.sub continuous_id).div_const _)
  have kg := k.comp' (continuousOn_const.prodMk continuousOn_snd)
    (show Set.MapsTo (fun p => (t,p.2)) (controlSet ×ˢ patch) (controlSet ×ˢ patch) from
      fun _ y => ⟨ht,y.2⟩)
  unfold Function.uncurry
  simp only [Pi.sub_apply,← smul_sub, sub_sub_sub_cancel_right]
  exact (g.comp (continuous_fst.comp continuous_snd)).continuousOn.smul (k.sub kg)

variable [Seed]

lemma heart_join (h : Strip.Family seed ∧ Strip.Family calm)
    (m : Cm ESU ∞ (mask false 0.22)) : Joined heart := by
  intro t ht
  exact ((m.continuous.comp continuous_snd).continuousOn.smul
    ((head_join h.1 t ht).sub (head_join h.2 t ht))).congr fun p _ => by
      simp only [Function.uncurry, Pi.sub_apply, heart, innerPart,pu,sm, ← smul_sub]
      rw [sub_sub_sub_comm]
      rfl

lemma warm_head {t} (h : Tail t) : Warm (head (seed t)) := by
  rw [← sub_add_cancel (head (seed t)) (sm t)]
  exact ⟨h.pulse.add h.smooth, fun p hp => by
    change pu t p + sm t p = _
    rw [(h.support _ hp).1,(h.support _ hp).2, add_zero]⟩

lemma warm_heart {t} (h : Tail t) (m : Cm ESU ∞ (mask false 0.22)) :
    Warm (heart t) :=
  ⟨m.smul h.pulse, fun p hp => by rw [heart,innerPart,(h.support p hp).2,smul_zero]⟩

end

open Action.Strip Leak

variable [Fleet] [Voyage] [Stage] [Seed] [RawKit] [Sparse] [Ribbon] [ClipAPI]
  [ErrorAPI] [ReflectionAPI] [ExtractionCost] [BaseAPI] [RoughAPI] [SpectralAPI]
  [BandAPI] [ZAPI]

lemma hot_band {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Bw N m⁻¹ (hotAt w) :=
  ((hot_ember hw).band Force.Cost.tone_faint).bw

variable [ConAPI]

omit [ClipAPI] [BaseAPI] [SpectralAPI] [BandAPI] [ZAPI] [ConAPI] in
lemma share2 {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Soot faint m (incomingAt w - hotAt w) :=
  (((ash_soot hw).mono Force.Cost.tone_faint .rfl).add
   ((calm_soot hw).mono Force.Cost.haze_faint .rfl)).congr (.of_forall (by
    intro
    rw [share, add_assoc, add_sub_cancel_left]))

lemma incoming_band {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Bw N m⁻¹ (incomingAt w) := by
  have a := hot_band hw
  have b := (share2 hw).band (by price [])
  simpa only [sub_add_cancel] using
    (b.widen a.axes a.axes.l_lo a.axes.p_lo).add a

variable [Primitive] [Basic]

lemma incoming_cont :
    Ev (WContinuousOn (temp 1) incomingAt controlSet) := by
  apply better_family
  · filter_upwards [clear_ev,Ribbon.tail,Basic.cont] with _ c w f
    rw [current]
    exact (head_join f.1).clip (fun _ h => warm_head (w _ h)) c
  · intro t ht
    simpa using ((incoming_band ht).motif 2).temp

lemma hot_cont : Ev (WContinuousOn (temp 1) hotAt controlSet) := by
  apply better_family
  · filter_upwards [clear_ev,Ribbon.tail,Basic.cont,(tile22 false).smooth]
      with _ c w f m
    exact (heart_join f m).clip (fun _ h => warm_heart (w _ h) m) c
  · intro t ht
    simpa using ((hot_band ht).motif 2).temp

end

/-! ## Collecting the bandwidth, L²-based costs, and time locality -/

variable [Request] [Design] [Scene]

section
variable [RawKit] [ClipAPI]

def wet [UIdx] (g : ESU → Res) := MemLp (wind g) 2 (cylVol.restrict ESU.half)

lemma clip_dry [UIdx] {g : ESU → Res} (c : Clear) (h : Early g)
    (m : wet g) (i : Pane) (d : 4 < arc 0 (mark i)) :
    wnorm 1 (RM.tile i (clipError (wind g))) ≤ 0 := by
  obtain ⟨C,b⟩ := ClipAPI.tile_bound
  refine (b i m (wind_per _)).trans ?_
  have z : wind g =ᵐ[iSlabVol (unroll i)] 0 := by
    have meas : MeasurableSet (iSlab (unroll i)) :=
      .inter (measurable_fst measurableSet_Icc) (z_cont.measurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem meas] with p hp
    apply h
    intro t
    apply not_lt_of_ge _ d
    apply (arc_triangle _ p.1 _).trans
    rw [show (4:ℝ)=1+3 by norm_num]
    apply add_le_add
    · rw [← arc_fold_right]
      apply (arc_le ..).trans
      have r := c.day t
      change 0 < fold p.1 ∧ fold p.1 < 0.01 at r
      rw [abs_le]; constructor <;> linarith
    · have ⟨l,r⟩ := hp.1
      apply (arc_le ..).trans
      rw [abs_le]; constructor <;> linarith
  rw [lpNorm, eLpNorm_congr_ae z]; simp

lemma clip_near [GalaxyAPI] [Sparse] [BrightSky] {g : Hy (ESU → Res)}
    (h : Ev (Early g)) (m : Ev (wet g))
    (b : OBall coarse 1 (clipError (wind g)) 1) :
    RM.Near (clipError (wind g)) 0 := by
  refine near_iff.mpr fun j hj => Agree.of_tile (by simpa using b) ?_
  intro i u
  simp only [sub_zero]
  have d : Ev (4 < arc 0 (mark i)) := by
    by_contra z
    apply hj
    refine Galaxy.trans ?_ u.symm
    have k := (ev_not.mpr z).mono fun v => And.intro (arc_nonneg 0 (mark i)) (le_of_not_gt v)
    simp only [Galaxy, mark_zero]
    price [k]
  refine ⟨0, ?_, ?_⟩
  · filter_upwards [clear_ev,h,m,d] with _ c x y z
    exact (((tile_shutter i).mbd.ap (ClipAPI.fits y).self).fits.self).mono (clip_dry c x y i z)
  · ugrow []

end

open Action.Strip Leak
section
variable [Pace] [Span] [GoodSpan] [Sparse] [Timing]

abbrev aimL [UIdx] := N ^ (1.3 : ℝ)
abbrev aimP [UIdx] := P 0 * N ^ (-0.8 * b)

lemma aimAxes : Axes aimL aimP := by
  unfold aimL aimP
  have e := (Timing.envelope 0).mono fun v => And.intro v.1 v.2.1
  constructor <;> price [e,Force.Cost.huge_m.same_poly]

omit [GoodSpan] in
lemma full_price (h : Ev (tT = fullT)) : m⁻¹ ≲[faint] aimP := by
  have p : Ev (P 0 = N ^ b * m⁻¹) := by
    filter_upwards [Timing.full_P,h] with _ e ht
    simpa [slow,slowLine, show foldTime 0 = 0 from fold_zero] using e ht 0
  unfold aimP
  price [p]

end

section
variable [Pace] [Dial] [Fleet] [Stage] [Seed] [RawKit] [Sparse] [Ribbon] [ClipAPI]
  [ErrorAPI] [ReflectionAPI] [ExtractionCost] [BaseAPI] [RoughAPI] [SpectralAPI]
  [BandAPI] [ZAPI] [ConAPI] [Primitive] [Basic] [Timing] [GalaxyAPI] [BrightSky]

theorem lit : Lit where
  cont := incoming_cont
  holds := by
    intro _ _ _ _ _
    have hw : Ev (control ∈ controlSet) := GoodShot.course.mono And.left
    have d := (tail hw).mono warm_head
    have e : Ev (Early (head (seed control))) :=
      d.mono fun g p hp => g.short p (fun x => hp (launch_early x))
    have k : Ev (wet (head (seed control))) :=
      (d.and clear_ev).mono fun g => (cyl_mem (g.1.clean g.2).cm.continuous).restrict _
    have h := incoming_band hw
    have s := share2 hw
    constructor
    · simp only [incoming,current]
      exact k.mono fun g => ClipAPI.bar g
    · simp only [incoming,current]
      exact k.mono fun g => ClipAPI.wall g
    · by_cases z : Ev ((1:ℝ)/2 ≤ control.1)
      · exact h.widen aimAxes (by price [])
          (full_price ((GoodShot.course.and z).mono fun g => g.1.2.trans (duration_full g.2)))
      have hz : Ev (incomingAt control - hotAt control = incoming) := by
        filter_upwards [ev_not.mpr z, hw, Basic.valid] with _ l w v
        rw [hot_zero ((v _ w).quiet (lt_of_not_ge l).le), sub_zero]
        rfl
      exact ((s.band (by price [])).congr hz).widen aimAxes aimAxes.l_lo aimAxes.p_lo
    · simp only [incoming,current]
      exact clip_near e k (by simpa only [current] using h.oball)
    · have a := ((hot_ember hw).energy le_rfl).mono Force.Cost.tone_faint
      simpa only [incoming,sub_add_cancel] using (s.temp 0.5).add
        (a.wmono_ev (.of_forall (temp_le_full (by norm_num))))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Force.lit

/-! ## Annular L∞ bound

The column carrying sharp estimates: project on an annulus, use
Swift kernel decay, and spend the extra inverse frequency to pay
for the scale mismatch between the four-dimensional kernel
and the three-dimensional bundle of lines.
-/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

variable [Fintype I] [Fintype J]

omit [Request] [Design] [Scene] in
lemma mat_bound {c : Budget} {A B : Hy ℝ} {M : Hy (Matrix I J ℂ)} {x : Hy (Arr J)}
    (m : ‖M‖ ≲[c] A) (h : ‖x‖ ≲[c] B) : ‖M *ᵥ x‖ ≲[c] A * B := by
  have e : Ev (‖M *ᵥ x‖ ≤ Fintype.card J * ‖M‖ * ‖x‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ =>
        (norm_mul_le _ _).trans (mul_le_mul
          ((norm_le_pi_norm _ _).trans (norm_le_pi_norm M i))
          (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))).trans (by simp [mul_assoc]; exact le_rfl)))
  ugrow [m,h,e]

section
variable [KernelAPI] {p : Hy ℝ}

lemma page_mass (d : Page) (x : Hy d.M) (hp : Ev (0 < p)) :
    (fun y => p ^ d.dim / (1 + p * d.cdist x y)^5)
      ≲g[faint,Gauge.L1 d.waves.μ] 1 := by
  apply GBound.lof_integral
  · exact (KernelAPI.Decay.integrable_tail d x hp _).mono fun m => m.norm
  have b := KernelAPI.Decay.integral_tail d x hp le_rfl
  have e : Ev ((∫ y, ‖p ^ d.dim / (1 + p * d.cdist x y)^5‖ ∂d.waves.μ) =
      ∫ y, p ^ d.dim / (1 + p * d.cdist x y)^5 ∂d.waves.μ) :=
    hp.mono fun h => integral_congr_ae (.of_forall fun y => by
      have n : 0 ≤ d.cdist x y := by
        cases d
        · exact dist_nonneg
        · exact le_max_of_le_right dist_nonneg
      exact Real.norm_of_nonneg (by positivity))

  ugrow [b,e]

variable {f : Hy (ESU → Arr I)} {X : Hy (COp I J)}

lemma swift_held (h : Held faint m f) (hr : Ev (CRep (coeff f) f))
    (hp : Ev (0 < p)) (hx : Swift .cyl faint 1 p 5 X)
    (x : Hy ESU) : ‖toFn (X (coeff f)) x‖ ≲[faint] m := by
  have e : Ev (toFn (X (coeff f)) x = ∫ y, kernel .cyl X x y *ᵥ f y ∂cylVol) :=
    (hr.and hx.reg).mono fun g => g.2.eval_rep g.1 x
  have b : ‖∫ y, kernel .cyl X x y *ᵥ f y ∂cylVol‖ ≲[faint] m * 1 := by
    refine GBound.lintegral ((page_mass .cyl x hp).lscaleOn Body (.of_forall body_ae)
      (fun y hy => (mat_bound (hx.bound x y) (h.val y hy)).trans ?_))
    simp only [one_mul,Real.norm_eq_abs]
    ugrow []
  have e' := e.mono fun v => congrArg norm v
  ugrow [b,e']

lemma swift_line (h : Line faint f) (hr : Ev (CRep (coeff f) f))
    (hp : Ev (0 < p)) (hx : Swift .cyl faint p⁻¹ p 5 X)
    (x : Hy ESU) : ‖toFn (X (coeff f)) x‖ ≲[faint] m := by
  let g : Hy (ESU → Arr J) := fun y => kernel .cyl X x y *ᵥ f y
  have e : Ev (‖toFn (X (coeff f)) x‖ ≤
      ‖∫ y, ∫ t, g (t,y) ∂timeVol ∂area3‖) := by
    filter_upwards [hr, hx.reg] with _ r k
    have eq : toFn (X (coeff f)) x = ∫ y, g y ∂cylVol := k.eval_rep r x
    rw [eq]
    by_cases b : Integrable g cylVol
    · exact (congrArg norm (integral_prod_symm _ b)).le
    · rw [integral_undef b,norm_zero]; exact norm_nonneg _
  have b : ‖∫ y, ∫ t, g (t,y) ∂timeVol ∂area3‖ ≲[faint] m * 1 := by
    refine GBound.lintegral ((page_mass .space x.2 hp).lscale (fun y => ?_))
    conv => rhs; ext; rw [mul_comm]

    have v : (fun t => f (t,y)) ≲g[faint,Gauge.L1 timeVol] m :=
      GBound.lof_integral (h.cont.mono fun c => (c.comp
        (continuous_id.prodMk continuous_const)).norm.integrableOn_Ioc) (h.mass y)
    refine GBound.lintegral (v.lscale fun t => ?_)
    apply mat_bound _ .rfl
    apply (hx.bound x (t,y)).trans
    let d : Hy ℝ := dist x.2 (y : S3)
    let D : Hy ℝ := cdist x (t,y)
    change p⁻¹ * p ^ 4 / (1 + p * D)^5 ≲[faint] ‖p ^ 3 / (1 + p * d)^5‖
    have r : Ev (0 ≤ d ∧ d ≤ D) := .of_forall ⟨dist_nonneg,le_max_right ..⟩
    simp only [Real.norm_eq_abs]
    ugrow [hp,r]
  ugrow [e,b]

end

def point (u : Hy (CField I)) : Prop :=
  ∀ x : Hy ESU, ‖toFn u x‖ ≲[faint] m

lemma point.zero : point (0 : Hy (CField I)) := by
  intro x; simp only [map_zero, Pi.zero_apply,norm_zero]; ugrow []

variable {u v : Hy (CField I)} {p : Hy ℝ}

lemma point.add (h : point u) (k : point v) : point (u + v) := by
  intro x
  simp only [map_add, Pi.add_apply]
  have e : Ev (‖toFn u x + toFn v x‖ ≤ ‖toFn u x‖ + ‖toFn v x‖) :=
    .of_forall (norm_add_le ..)
  ugrow [e,h x,k x]

lemma point.congr (h : point u) (k : Ev (u = v)) : point v := by
  intro x
  have e := k.mono fun i => congrArg (fun u => ‖toFn u x‖) i
  ugrow [e,h x]

section
variable [GlideAPI] [RoughAPI] {X : Hy (COp I J)}

lemma focus_op {K : Type} [Fintype K] {Y : Hy (COp K I)}
    (hp : Ev (1 ≤ p)) (hx : ZoomSmooth faint 1 p X) {k : ℝ}
    (hy : Smooth .base 1 k Y) :
    Swift .cyl faint (p^k) p 5 (X ⊚ Y) := by
  apply ZoomSmooth.swift _ hp
  intro r
  have h := (hx (r-k)).mul (hy.mono_budget faint.base_le)
  rw [sub_add_cancel] at h
  exact h.mono (by ugrow [hp])

variable [KernelAPI]

lemma Soot.focus [ConAPI] (h : Soot faint m (@u))
    (hp : Ev (1 ≤ p)) (hx : ZoomSmooth faint 1 p X) :
    point (X u) := by
  induction h with
  | @gen _ _ f Y hf hy =>
    refine point.congr ?_ (((hx 0).tt le_rfl).ready.mul_ap (hy.tt le_rfl).ready
      (hf.motif 0).conorm)
    exact swift_held hf.held hf.rep
      (hp.mono fun q => zero_lt_one.trans_le q)
      (by simpa using focus_op hp hx hy)
  | zero => simp only [map_zero]; exact point.zero
  | add _ _ a b => simp only [map_add]; exact a.add b
  | congr _ e a => exact a.congr (e.mono fun k => congrArg _ k)

lemma Ember.focus [BaseAPI] [Sparse] (h : Ember tone (@u))
    (hp : Ev (1 ≤ p)) (hx : ZoomSmooth faint 1 p X) :
    point (X u) := by
  induction h with
  | @gen _ _ _ _ f Y hf hy =>
    refine point.congr ?_ (((hx 0).tt le_rfl).ready.mul_ap (hy.tt (by norm_num)).ready
      hf.full.conorm)
    have l := hf.line le_rfl
    exact swift_line ⟨l.cont,fun x => (l.sup x).mono Cost.tone_faint,
      fun x => (l.mass x).mono Cost.tone_faint⟩
      (hf.clean.mono fun k => CRep.of_continuous k.per k.cm.continuous)
      (hp.mono fun q => zero_lt_one.trans_le q)
      ((focus_op hp hx hy).mono (by ugrow [hp]))
  | zero => simp only [map_zero]; exact point.zero
  | add _ _ a b => simp only [map_add]; exact a.add b
  | congr _ e a => exact a.congr (e.mono fun k => congrArg _ k)

end

section
omit [Request] [Design] [Scene]
open Null

def glitter (x : ℝ) := Real.smoothTransition (2*x) * bumpBand x

lemma glitter_nonneg {x} (h : 0 ≤ x) : glitter x = bumpBand x := by
  rcases le_total 1 (2*x) with g|g
  · rw [glitter,Real.smoothTransition.one_of_one_le g, one_mul]
  · have z : bumpBand x = 0 := by
      rw [bumpBand,bumpLow,bumpLow,Real.smoothTransition.one_of_one_le,
        Real.smoothTransition.one_of_one_le, sub_self] <;> nlinarith
    rw [glitter,z,mul_zero]

lemma glitter_cut : RingCut glitter := by
  have c := Real.smoothTransition.contDiff (n := ⊤)
  have b : ContDiff ℝ ∞ bumpLow := c.comp (contDiff_const.sub (contDiff_id.pow 2))
  refine ⟨(c.comp (contDiff_const.mul contDiff_id)).mul
    (b.sub (b.comp (contDiff_const.mul contDiff_id))), 2, by norm_num,fun x h => ?_⟩
  have g : 0 < x := by
    by_contra! z
    exact h (by rw [glitter,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  rw [glitter_nonneg g.le,bumpBand,bumpLow,bumpLow] at h
  constructor
  · by_contra! z
    apply h
    rw [Real.smoothTransition.one_of_one_le,Real.smoothTransition.one_of_one_le,
      sub_self] <;> nlinarith
  · by_contra! z
    apply h
    rw [Real.smoothTransition.zero_of_nonpos,Real.smoothTransition.zero_of_nonpos,
      sub_self] <;> nlinarith

variable [Period]

def glint (p : ℝ) : COp Ix.State Ix.State :=
  MatOp.diag fun i => glitter (lam i.1 / p)

lemma cut_eq [MirrorOK] {p : ℝ} (hp : 0 ≤ p) {x} (hx : reflectState .wall x = x) :
    cut p x = (2 : ℂ)⁻¹ • (glint p x + reflectState .wall (glint p x)) := by
  have e : (MatOp.diag fun i => bumpBand (lam i.1 / p)) = glint p := by
    unfold glint
    congr 1
    funext i
    rw [glitter_nonneg (div_nonneg (lam_pos _).le hp)]
  unfold cut cutOp
  rw [e,MatOp.smul_ap,MatOp.add_ap,(MirrorOK.state.rowFin .wall).mul_ap,
    glint,MatOp.diag_mul_ap,hx]

end

variable [KernelAPI] [MirrorOK] [ReflectionAPI] [GlideAPI] [BaseAPI]

lemma cut_point [RoughAPI] (hp : Ev (1 ≤ p))
    (x : Hy (CField Ix.State)) (hm : Ev (reflectState .wall x = x))
    (hf : Ev (Fits 1 x))
    (cost : ∀ X : Hy (COp Ix.State Ix.State), ZoomSmooth faint 1 p X → point (X x)) :
    point (Null.cut p x) := by
  have X : ZoomSmooth faint 1 p (glint p) := fun k => ((focus_lam glitter_cut hp).zoom k).smooth
  let y : Hy (CField Ix.State) := glint p x
  let M : Hy (ESU → Matrix Ix.State Ix.State ℂ) := fun p => viaStateMat .wall p.2
  have c : Coeff .base 1 M := MirrorOK.state.coef .wall
  intro z
  let r := Reflection.wall
  have e : Ev (‖toFn (Null.cut p x) z‖ ≤ ‖(2 : ℂ)⁻¹‖ *
      (‖toFn y z‖ + ‖M z *ᵥ toFn y (r.map z)‖)) := by
    filter_upwards [hp,hm,hf,c.cm 0,(X.swift hp 0).reg] with _ h k f m a
    have cont : Continuous (toFn y) := a.toFn_continuous f
    obtain ⟨_,b⟩ := a.exists_mbd
    have rep : CRep y (toFn y) := .to_fn (b.ap f.self).fits
    have mcont := cont.comp (ReflectionAPI.map_smooth r).continuous
    have g : toFn (reflectState .wall y) z = M z *ᵥ toFn y (r.map z) :=
      (MirrorOK.state.rep r rep).toFn_at (m.continuous.matrix_mulVec mcont).continuousAt
    rw [← g,cut_eq (zero_le_one.trans h) k,map_smul,map_add,Pi.smul_apply,
      Pi.add_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)
  have py : point y := cost _ X
  have b := mat_bound ((c.val z).mono faint.base_le) (py (r.map z))
  ugrow [e,py z,b]

variable [Pace] [Dial] [Fleet] [Stage] [Seed] [RawKit] [Sparse] [Ribbon] [ClipAPI]
  [ErrorAPI] [ExtractionCost] [RoughAPI] [SpectralAPI] [ConAPI]

theorem worthy [Lit] : Worthy where
  good := by
    intro _ _ _ _ _
    have hw : Ev (control ∈ controlSet) := GoodShot.course.mono And.left
    have h := Lit.holds
    refine ⟨h.bw.motif 8,h.mirror,fun p hp => ?_⟩
    have gp : Ev (1 ≤ p) := hp.mono fun v => by
      obtain ⟨n,_,e⟩ := Finset.mem_image.mp v
      rw [← e]
      exact one_le_pow₀ (by norm_num)
    refine cut_point gp _ h.mirror h.bw.fits (fun X hx => ?_)
    refine (((share2 hw).focus gp hx).add ((hot_ember hw).focus gp hx)).congr
      (.of_forall ?_)
    intro
    rw [← map_add,sub_add_cancel]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Force.worthy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
