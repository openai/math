module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Dual execution

Proofs for `KeyAPI`; see there.
-/

set_option autoImplicit false

noncomputable section
section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal Set Filter SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

variable {e : Env} {laser : Bool}

/-! ## Installation -/

lemma pullback {s : Site} {n : ℕ} (h : Cyl.IsCd n s.g) (c : Cyl.Ch) :
    ContDiff ℝ n (Cyl.back c s.g) :=
  Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (h.contDiffAt hx).contDiffWithinAt) _

lemma reg_marks {s : Site} {n : ℕ} (h : Cyl.IsCd n s.g) {c} :
    Hb.MarkReg n c s.i s.program :=
  fun _ _ => (pullback h .i).contDiffAt

lemma make [SiteCore] [Hb.MarkAPI] {s : Site} {a : Hb.Aperture}
    (hl : Legit e)
    (hm : Hb.IsMarked (e.job s.P) s.i s.program)
    (hg : PolicyGrade e s)
    (ht : e.policy.Supports s)
    (ha : a.Open (e.job s.P) s.i s.program) (haU : a.U ⊆ keyhole) :
    ∃ c, Keyed e s c ∧ c.kit.Mounted c.job a.U s.i c.knobs s.program ∧
      (∀ n ∈ c.job.c.nodes, (c.kit.setting n).keep ⊆ a.keep n) ∧
      e.policy.Special s c.device c.knobs := by
  have hr : Cyl.IsCd (e.job s.P).loss s.g :=
    ⟨hg.cd.at_zero, fun hx =>
      (hg.cd.contDiffAt hx).of_le (Nat.cast_le.mpr (Nat.le_add_left _ 6))⟩
  obtain ⟨k, z, hk⟩ := Hb.MarkAPI.build hm (reg_marks hr) ha e.θ.S
  obtain ⟨d, w, he⟩ := hl.license.install hg ht
  obtain ⟨z', hi, hz, hw⟩ :=
    stitch (hl.license.valid hg ht (he w (eqOn_refl _ _)).1).disjoint z w
  have ⟨ha, hm⟩ := Hb.MarkAPI.inactive hk.works hk.mounted.accepts hz (eqOn_refl _ _)
  have hm' := Hb.MarkAPI.mount_congr hk.works hk.mounted ha hm
  exact ⟨⟨_, k, d, z', 0, 0⟩, ⟨rfl, rfl, rfl, hi, hk.works, hm'.mono haU,
    hl.license.valid hg ht (he z' hw).1⟩, hm', hk.keep, (he z' hw).2⟩

variable [SiteCore] [SiteData]

omit [SiteData] in
lemma Legit.eastDepth_le (h : Legit e) : e.eastDepth ≤ e.θ.display := by
  rw [Env.eastDepth, h.depth]
  unfold Turf.display Turf.xt
  upar at (show e.θ.Valid from h.farm.turf).tower

omit [SiteData] in
lemma Legit.loss_le (h : Legit e) {P : ℝ} : (e.job P).loss ≤ e.θ.display :=
  (Nat.le_add_left _ 6).trans h.eastDepth_le

lemma Story.cd_loss {s : Show e.θ} (hs : Story e laser s) {P : ℝ} :
    Cyl.IsCd (e.job P).loss s.site.g :=
  ⟨hs.display.at_zero, fun hx =>
    (hs.display.contDiffAt hx).of_le (Nat.cast_le.mpr hs.legit.loss_le)⟩

lemma Story.grade' {s : Show e.θ} (hs : Story e laser s) : PolicyGrade e s.site :=
  ⟨⟨_, hs.posture.header⟩, hs.display.at_zero, fun hx =>
    (hs.display.contDiffAt hx).of_le (Nat.cast_le.mpr hs.legit.eastDepth_le)⟩

/-! ## The two footprints -/

section
omit [SiteCore] [SiteData]

lemma openI : IsOpen keyhole :=
  isOpen_Iio.preimage (continuous_rad.comp continuous_sp)

lemma reg_congr {n} {U} {g g'} (h : Hb.MetricOn n U g) (he : ∀ x ∈ U, g =ᶠ[𝓝 x] g') :
    Hb.MetricOn n U g' := by
  intro x hx
  obtain ⟨hg, hc⟩ := h x hx
  have hx' := he x hx
  exact ⟨⟨hg.cd.congr_of_eventuallyEq hx'.symm,
    (hg.sliced_near.and hx').mono fun _ hh => hh.2 ▸ hh.1⟩, hc.congr_of_eventuallyEq hx'.symm⟩

end

omit [SiteData] in
lemma Legit.display_ge (h : Legit e) : 4 ≤ e.θ.display := by
  refine le_trans ?_ (h.loss_le (P := 0))
  have := (e.job 0).loss_bound
  omega

namespace Story

variable {s : Show e.θ} (hs : Story e laser s)
include hs

lemma reg {U : Set (V 4)} (ho : IsOpen U) (c : Cyl.Ch)
    (hslice : ∀ x ∈ U, Sliced (Cyl.back c s.site.g x)) :
    Hb.MetricOn e.θ.display U (Cyl.back c s.site.g) := by
  intro x hx
  have h := (pullback hs.display c).contDiffAt (x := x)
  have : 2 ≤ e.θ.display := le_trans (by decide) hs.legit.display_ge
  exact ⟨⟨h.of_le (by exact_mod_cast this),
    (ho.eventually_mem hx).mono fun _ hy => hslice _ hy⟩, h⟩

lemma regI : Hb.MetricOn e.θ.display keyhole s.site.i :=
  hs.reg openI .i fun x (hx : rad (sp x) < 0.130) =>
    hs.posture.header.base.sliced_i (hx.le.trans (by norm_num))

lemma sliceE : ∀ x ∈ eastWindow, Sliced (s.site.e x) :=
  fun _ hx => hs.posture.header.base.sliced_eP (le_trans (by norm_num) hx)

lemma protected_cover : KeyCover e s := by
  have hi x (hx : x ∈ keyhole) : sp x ∈ Ha.ki :=
    le_trans (show rad _ ≤ 0.130 from le_of_lt hx) (by norm_num)
  have he x (hx : x ∈ eastWindow) : sp x ∈ Ha.ke s.cap := by
    rw [hs.cap]
    exact ⟨hx, (radF_lt _).le.trans (by norm_num)⟩
  have ei x (hx : x ∈ keyhole) : s.site.i =ᶠ[𝓝 x] s.I :=
    (openI.eventually_mem hx).mono fun _ hy => hs.mantle.i _ (hi _ hy)
  have ee : EqOn s.site.e s.E eastWindow :=
    fun _ hx => hs.mantle.e _ (he _ hx)
  exact ⟨fun _ => hi _, fun _ => he _, ei, ee,
    reg_congr hs.regI ei, fun _ hx => ee hx ▸ hs.sliceE _ hx⟩

end Story

/-! ## Duality -/

variable {s : Console e.θ}

section
variable [Hb.MarkAPI]

lemma dual (hs : Story e laser s.toShow) (hp : Function.Periodic s.I (tx s.P 0))
    (hj : s.cmd.job = e.job s.site.P)
    (hz : ∀ i, i ∉ s.cmd.active → s.cmd.knobs i = 0)
    (hw : s.cmd.kit.Works s.cmd.job e.θ.S)
    (ha : s.cmd.kit.Accepts s.cmd.job keyhole s.site.i s.cmd.knobs s.cmd.slip)
    (hr : s.cmd.kit.source s.cmd.job s.site.i = s.site.shell.red 0)
    (hd : s.cmd.device.Works e.eastDepth)
    (ho : s.cmd.device.Live s.site.e s.cmd.knobs) :
    Stereo e s := by
  rw [← hs.period] at hj
  have hc : ContDiff ℝ s.cmd.job.loss s.site.i :=
    hj.symm ▸ (pullback (hs.cd_loss (P := s.P)) .i)
  have hf := hs.protected_cover
  obtain ⟨ha', hm⟩ := Hb.MarkAPI.localized hw ha (fun _ _ _ => hc.contDiffAt)
    (show Function.Periodic s.I _ from by rw [hj]; exact hp)
    (fun _ hx => (hf.agreeI _ (interior_subset hx)).eq_of_nhds)
  obtain ⟨hl, he, -⟩ := hd.locality hf.agreeE (eqOn_refl s.cmd.knobs _)
  exact ⟨hj, hz, hw, ha, ha', hr, hm.source.symm.trans hr, hm,
    by rw [hj]; exact hd, ho, hl.mp ho, fun _ hi => he hi⟩

end

omit [SiteCore] [SiteData] in
lemma Stereo.detune' (h : Stereo e s) (hs : s.cmd.slip = 0) {n} (hn : n ∈ s.cmd.job.c.nodes) :
    s.cmd.kit.detune s.cmd.job s.site.i n = s.detune n := by
  rw [← h.detune hn, Cmd.detune, Cmd.opening, hs, Hb.opening, Pi.zero_apply,
    mul_zero, zero_div, sq, mul_zero, add_zero]

omit [SiteCore] [SiteData] in
lemma actual_accepts (hk : Keyed e s.site s.cmd) :
    s.cmd.kit.Accepts s.cmd.job keyhole s.site.i s.cmd.knobs s.cmd.slip := by
  rw [hk.slip]; exact hk.mounted.accepts

omit [SiteCore] [SiteData] in
lemma source_actual (hk : Keyed e s.site s.cmd) (hm : SiteMarks e s.site) :
    s.cmd.kit.source s.cmd.job s.site.i = s.site.shell.red 0 :=
  hk.mounted.represents.source.trans hm.geo.source

lemma stereo_keyed [Hb.MarkAPI]
    (hs : Story e laser s.toShow) (hm : SiteMarks e s.site) (hk : Keyed e s.site s.cmd)
    (hp : Function.Periodic s.I (tx s.P 0)) :
    Stereo e s ∧ Stereo.Zero e s := by
  have h := dual (s := s) hs hp hk.job hk.inactive hk.works (actual_accepts hk)
    (source_actual hk hm) hk.east.works hk.east.live
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · have ha := h.accepts
    have he := h.agrees
    rw [hk.slip] at ha he
    exact Hb.MarkAPI.mount_congr hk.works hk.mounted ha he
  · intro n hn
    rw [← h.detune' hk.slip hn]
    exact hk.mounted.calibrated.zero n hn
  · intro r hr
    rw [← h.row hr, Cmd.row, hk.slip, hk.tilt]
    exact hk.mounted.calibrated.rows r hr
  · exact fun i hi => (h.pin i hi).symm.trans (hk.east.zero i hi)

lemma forge [Hb.MarkAPI] {p : Hb.Program}
    (hs : Story e laser s.toShow) (h : Stereo e s)
    (hp : s.site.program = playbill p s.site.shell s.cmd)
    (hd : s.cmd.device.Zero s.site.e s.cmd.knobs → EastMount e s.site s.cmd.device s.cmd.knobs)
    (hm : Hb.IsMarked (e.job s.site.P) s.site.i s.site.program → SiteMarks e s.site) :
    Rekey e s := by
  have hj : s.cmd.job = e.job s.site.P := h.job.trans (congrArg (fun x => e.job x) hs.period)
  suffices mount : s.cmd.slip = 0 → s.cmd.tilt = 0 →
      (∀ n ∈ s.cmd.job.c.nodes, s.detune n = 0) →
      (∀ r ∈ s.cmd.job.rows, s.outputs (.row r) = 0) →
      s.cmd.kit.Mounted s.cmd.job keyhole s.site.i s.cmd.knobs s.site.program by
    rw [← hj] at hm
    have west := fun hu ht he hr => hm (Hb.MarkAPI.mounted h.works (mount hu ht he hr))
    exact ⟨h, west, fun hu ht he hr hz =>
      ⟨⟨hj, hu, ht, h.inactive, h.works, mount hu ht he hr,
        hd (fun i hi => (h.pin i hi).trans (hz i hi))⟩, west hu ht he hr⟩⟩
  intro hu ht he hr
  rw [hp]
  apply Hb.MarkAPI.solve h.works
  · rw [← hu]; exact h.actual
  · exact fun n hn => (h.detune' hu hn).trans (he n hn)
  · exact fun r h' => by rw [← hu, ← ht]; exact (h.row h').trans (hr r h')

/-! ## Identifying the red phase -/

omit [SiteCore] [SiteData] in
/-- The red phase read by a safe kit agrees with any nearby choice
of periodic point. -/
lemma located [Frame.ReadingAPI] {j g k z u U}
    (ha : Hb.MarkKit.Accepts k j U g z u)
    {ι : Type} {l : Filter ι} {g' : ι → Met} {f : ι → Phase}
    (hg : Hb.TendsMetric j j.loss (interior U) l g' g)
    (hf : Tendsto f l (𝓝 (k.source j g)))
    (hx : ∀ᶠ i in l, Frame.Fixed j.P (g' i) (f i)) :
    ∀ᶠ i in l, k.source j (g' i) = f i := by
  obtain ⟨_, hr⟩ := ha.valid.red
  have hh : Frame.Hit j.a j.P g k.seed (interior U) := ⟨hr.facts.present, ha.safe⟩
  have hm : 2 ≤ j.loss := by have := j.loss_bound; omega
  have p := hg.dummy hm (0 : ℝ)
  have hp : Frame.Periods j.loss l (fun _ _ => j.P) (fun i _ => g' i)
      (fun _ => j.P) (fun _ => g) (0 : ℝ) :=
    ⟨p.periodic, p.eventuallyPeriodic, tendsCAt_const tendsto_const_nhds⟩
  have follows := (Frame.continue_seed (b := fun _ => k.seed) (bi := fun _ _ => k.seed)
    hm hp isOpen_interior hh
    (fun x hd t ht => p.plot _ ((ha.safe x hd).1.mem _ (Icc_subset_uIcc ht)))
    continuousAt_const tendsto_const_nhds).follow
  obtain ⟨C, hC⟩ := (follows.facts hm).residual
  have lim := tendsto_id.prodMk ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hf)
  filter_upwards [lim.eventually hC, hx] with i hi hfixed
  have : dist (f i) (k.source j (g' i)) ≤ C * dist (f i) (pRay (g' i) 0 (f i) j.P) := hi.2
  rw [hfixed.fixed, dist_self, mul_zero] at this
  exact (dist_le_zero.mp this).symm

namespace KeyDrift

variable {t : Hy (Console e.θ)} (h : KeyDrift e laser s t)
include h

lemma period : Ev (t.site.P = s.cmd.job.P) := by
  rw [h.keyed₀.job]
  exact h.shells.same_P

lemma tendsI [HeaderFace] :
    Hb.TendsMetric s.cmd.job s.cmd.job.loss (interior keyhole) uf
      (fun _ => t.site.i) s.site.i where
  tends x _ := by
    refine (Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.high .i x (mem_univ x)).of_le ?_
    rw [h.keyed₀.job]
    exact Nat.cast_le.mpr h.story₀.legit.loss_le
  base x hx := (h.story₀.regI x (interior_subset hx)).1
  sliced x hx := by
    filter_upwards [tendsto_fst.eventually h.story,
      tendsto_snd.eventually (openI.eventually_mem (interior_subset hx))]
      with _ hs hy
    exact (hs.regI _ hy).1.sliced_near.self_of_nhds
  periodic := h.keyed₀.mounted.accepts.periodic
  eventuallyPeriodic := by
    filter_upwards [h.story, h.period] with _ hs hp
    rw [← hp]
    exact hs.posture.header.frame_red.periodic

lemma bill [HeaderFace] [Hb.MarkAPI] :
    Tendsto (fun _ : UIdx => t.site.program) uf (𝓝 s.site.program) := by
  refine (Hb.MarkAPI.tendsto_update h.keyed₀.works h.keyed₀.mounted h.tendsI h.knobs.west).congr' ?_
  filter_upwards [h.program, h.kit, h.job] with _ hp hk hj
  rw [hp, playbill, hk, hj]

lemma accepts [HeaderFace] [Hb.MarkAPI] :
    Ev (t.cmd.kit.Accepts t.cmd.job keyhole t.site.i t.cmd.knobs t.cmd.slip) := by
  filter_upwards [Hb.MarkAPI.eventually_accepts h.keyed₀.works
    (actual_accepts h.keyed₀) h.tendsI h.knobs.west h.slip, h.kit, h.job] with _ ha hk hj
  rw [hk, hj]
  exact ha

lemma source [Frame.ReadingAPI] [HeaderFace] [HeaderStrong] :
    Ev (t.cmd.kit.source t.cmd.job t.site.i = t.site.shell.red 0) := by
  have hf : Ev (Frame.Fixed s.cmd.job.P t.site.i (t.site.shell.red 0)) := by
    filter_upwards [h.story, h.period] with _ hs hp
    rw [← hp]
    exact hs.posture.header.frame_red.toFixed
  have ht := ((h.story₀.posture.header.faceConvergence' h.shells).red 0 trivial).tendsto_apply
    tendsto_const_nhds
  rw [← source_actual h.keyed₀ h.marks₀] at ht
  filter_upwards [located (actual_accepts h.keyed₀) h.tendsI ht hf, h.kit, h.job] with _ he hk hj
  rw [hk, hj]
  exact he

lemma high_east :
    TendsCOn e.eastDepth uf (fun _ => t.site.g) s.site.g Cyl.X :=
  fun x hx => (h.high x hx).of_le (Nat.cast_le.mpr h.story₀.legit.eastDepth_le)

lemma live : Ev (t.cmd.device.Live t.site.e t.cmd.knobs) := by
  have ht := Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.high_east .f
  have hm : MR.Moving e.eastDepth eastWindow 0 uf (fun _ => t.site.e) s.site.e :=
    { base :=
      { cd := fun x _ => (ht x trivial).contDiffAt
        symm := fun _ _ => .of_forall fun _ => Cyl.back_symm .f _ _
        periodic := fun _ => by simp }
      tends := fun x _ => ht x trivial
      symm := fun _ _ => .of_forall fun _ => Cyl.back_symm .f _ _
      periodic := .of_forall fun _ _ => by simp }
  have hn : 2 ≤ e.eastDepth :=
    (by decide : 2 ≤ 6).trans (Nat.le_add_right _ _)
  filter_upwards [h.keyed₀.east.works.persists hn h.keyed₀.east.live hm
    h.story₀.sliceE h.knobs.east, h.device] with _ hl he
  rw [he]; exact hl

lemma mount : Ev (t.cmd.device.Zero t.site.e t.cmd.knobs →
    EastMount e t.site t.cmd.device t.cmd.knobs) := by
  refine ev_imp.mpr fun hz => ?_
  have hg : Ev (PolicyGrade e t.site) := h.story.mono fun hs => hs.grade'
  have hr : Ev (t.site.record = s.cmd.device.update t.site.e t.cmd.knobs s.site.record) := by
    filter_upwards [h.record, h.device] with _ h he
    rwa [← he]
  have hz' : Ev (s.cmd.device.Zero t.site.e t.cmd.knobs) := by
    filter_upwards [hz, h.device] with _ h he
    rwa [← he]
  have hl := h.story₀.legit.license
  have he := hl.drift (t := t.site) (z := t.cmd.knobs) h.story₀.grade'
    h.keyed₀.east h.move hg h.high_east h.knobs.east hr hz'
  filter_upwards [he, hg, h.device] with _ he hg hd
  rw [hd]
  exact hl.valid hg he.1 he.2

variable [HeaderFace] [Hb.MarkAPI] [SiteContinuation]

lemma marks :
    Ev (Hb.IsMarked (e.job t.site.P) t.site.i t.site.program → SiteMarks e t.site) :=
  ev_imp.mpr fun hk => h.marks₀.strong h.story₀.posture.header
    ⟨h.shells, h.dirty, h.bill, fun x hx =>
      (h.high x hx).of_le (Nat.cast_le.mpr h.story₀.legit.loss_le), hk⟩

lemma transfer [Frame.ReadingAPI] [HeaderStrong] :
    Ev (Rekey e t) := by
  filter_upwards [h.story, h.periodic, h.program, h.accepts, h.source, h.live, h.mount, h.marks,
    h.job, h.inactive, h.kit, h.shells.same_P, h.device]
    with _ hs hp hb ha hr hl he hm hj hz hk hP hd
  refine forge hs (dual hs hp ?_ hz ?_ ha hr ?_ hl) hb he hm
  · rw [hj, show t.site.P = s.site.P from hP]
    exact h.keyed₀.job
  · rw [hk, hj]; exact h.keyed₀.works
  · rw [hd]; exact h.keyed₀.east.works

end KeyDrift

/-! ## Assembly -/

variable [HeaderFace] [Hb.GraphPersistenceAPI]

lemma aperture {s : Show e.θ} (hs : Story e laser s) (hm : SiteMarks e s.site) :
    (Hb.Aperture.simple keyhole).Open (e.job s.site.P) s.site.i s.site.program := by
  apply Hb.Aperture.open_simple
  rw [openI.interior_eq]
  intro y hy
  have hle := sub_nonpos.mp (hm.geo.protected_gap hy)
  exact lt_of_le_of_lt hle (lt_trans (hs.posture.header.front.band _ _).2
    (by norm_num : (0.104 : ℝ) < 0.130))

variable [Hb.MarkAPI]

public theorem makeKey [HeaderStrong] [SiteContinuation] [Frame.ReadingAPI] : KeyAPI where
  make := make
  exists_keyed hs hm ht := by
    obtain ⟨c, hc, _⟩ := make hs.legit hm.marked hs.grade' ht
      (aperture hs hm) (subset_refl _)
    exact ⟨c, hc⟩
  playbill_self h := Hb.MarkAPI.update h.mounted.represents
  grade hs := hs.grade'
  cover hs := hs.protected_cover
  stereo := stereo_keyed
  drift h := ⟨h.bill, h.transfer⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.makeKey

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
