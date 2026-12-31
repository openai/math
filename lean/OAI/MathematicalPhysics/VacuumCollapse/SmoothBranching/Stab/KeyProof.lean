module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Dual execution

Proofs for `KeyAPI`; see there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.UPar

open Cal Set Filter Bichar Ultra
open scoped Topology Matrix.Norms.Elementwise

variable {e : Env} {laser : Bool}

/-! ## Installation -/

lemma rational_dir (x : V 3) (hx : rad x = 1) :
    ∃ v : V 3, x ⬝ᵥ v < 0 ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    rw [show x = 0 from funext h, rad_zero] at hx
    exact zero_ne_one hx
  obtain ⟨q, hq⟩ : ∃ q : ℚ, x i * q < 0 := by
    rcases hi.lt_or_gt with h | h
    · exact ⟨1, by simpa only [Rat.cast_one, mul_one]⟩
    · exact ⟨-1, by simpa only [Rat.cast_neg, Rat.cast_one, mul_neg_one, neg_lt_zero]⟩
  refine ⟨Pi.single i (q : ℝ), by rwa [dotProduct_single], fun j => ?_⟩
  obtain rfl | h := eq_or_ne j i
  · exact ⟨q, Pi.single_eq_same _ _⟩
  · exact ⟨0, by rw [Pi.single_eq_of_ne h, Rat.cast_zero]⟩

section
variable [Pin.DeviceAPI] [Hb.MarkAPI] {s : Site} {a : Hb.Aperture} {W : Set (V 4)} {x : Phase}

lemma install {k z}
    (hk : Hb.MarkKit.Built k (e.job s.P) e.θ.S a s.i z s.program)
    (ht : e.pinned = true → Pin.Tangency s.e s.P e.K x) (haU : a.U ⊆ keyhole)
    (hW : e.pinned = true → Through s.e (interior W) 0 x s.P) (hWc : W ⊆ Pin.cage e.K) :
    ∃ c, Keyed e s c ∧ c.kit.Mounted c.job a.U s.i c.knobs s.program ∧
      (e.pinned = true → c.device.Centered s.e s.P W x) ∧
      c.kit = k ∧ ∀ i, ∃ q : ℚ, c.device.dir i = (q : ℝ) := by
  classical
  obtain ⟨D, hc, hr⟩ : ∃ D : Pin.Device, (e.pinned = true → D.Centered s.e s.P W x) ∧
      ∀ i, ∃ q : ℚ, D.dir i = (q : ℝ) := by
    by_cases hp : e.pinned = true
    · obtain ⟨v, hv, hr⟩ := rational_dir _ (ht hp).unit
      obtain ⟨D, hD, _, hc⟩ := (ht hp).exists_centered (hW hp) v hv
      exact ⟨D, fun _ => hc, hD.symm ▸ hr⟩
    · exact ⟨⟨0, 0, 0⟩, fun h => (hp h).elim, fun _ => ⟨0, Rat.cast_zero.symm⟩⟩
  let j := e.job s.P
  let z' i := if i ∈ j.keys then z i else 0
  have hz : EqOn z z' ↑j.keys := fun _ hi => (ite_eq_left (Finset.mem_coe.mp hi)).symm
  have ⟨ha, hm⟩ := Hb.MarkAPI.inactive hk.works hk.mounted.accepts hz (eqOn_refl _ _)
  have hm' := Hb.MarkAPI.mount_congr hk.works hk.mounted ha hm
  refine ⟨⟨j, k, D, z', 0, 0⟩, ⟨rfl, rfl, rfl, fun _ hi => ite_eq_right hi, hk.works, hm'.mono haU,
    ?_, ?_⟩, hm', hc, rfl, hr⟩
  · exact fun hp => (hc hp).state_eq.symm ▸ (hc hp).mono hWc
  · exact fun hp => (hc hp).state_eq.symm ▸ ht hp

end

lemma pullback {s : Site} {n : ℕ} (h : Cyl.IsCd n s.g) (c : Cyl.Ch) :
    ContDiff ℝ n (Cyl.back c s.g) :=
  Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (h.contDiffAt hx).contDiffWithinAt) _

lemma reg_marks {s : Site} {n : ℕ} (h : Cyl.IsCd n s.g) {c} :
    Hb.MarkReg n c s.i s.program :=
  fun _ _ => (pullback h .i).contDiffAt

lemma make [Pin.DeviceAPI] [Hb.MarkAPI] {s : Site} {a : Hb.Aperture} {W : Set (V 4)} {x : Phase}
    (hm : Hb.IsMarked (e.job s.P) s.i s.program)
    (hr : Cyl.IsCd (e.job s.P).loss s.g)
    (ht : e.pinned = true → Pin.Tangency s.e s.P e.K x)
    (ha : a.Open (e.job s.P) s.i s.program) (haU : a.U ⊆ keyhole)
    (hW : e.pinned = true → Through s.e (interior W) 0 x s.P) (hWc : W ⊆ Pin.cage e.K) :
    ∃ c, Keyed e s c ∧ c.kit.Mounted c.job a.U s.i c.knobs s.program ∧
      (∀ n ∈ c.job.c.nodes, (c.kit.setting n).keep ⊆ a.keep n) ∧
      (e.pinned = true → c.device.Centered s.e s.P W x) := by
  obtain ⟨_, _, hk⟩ := Hb.MarkAPI.build hm (reg_marks hr) ha e.θ.S
  obtain ⟨c, h, hc, hd, he, _⟩ := install hk ht haU hW hWc
  exact ⟨_, h, hc, by rw [h.job, he]; exact hk.keep, hd⟩

variable [SiteCore] [SiteData]

omit [SiteData] in
lemma Legit.loss_le (h : Legit e) {P : ℝ} : (e.job P).loss ≤ e.θ.display := by
  rw [h.job_loss]
  unfold Turf.display Turf.xt
  upar at (show e.θ.Valid from h.farm.turf).tower

lemma Story.cd_loss {s : Show e.θ} (hs : Story e laser s) {P : ℝ} :
    Cyl.IsCd (e.job P).loss s.site.g :=
  ⟨hs.display.at_zero, fun hx =>
    (hs.display.contDiffAt hx).of_le (Nat.cast_le.mpr hs.legit.loss_le)⟩

omit [SiteCore] [SiteData] in
lemma through {s : Site} {x} (ht : Pin.Tangency s.e s.P e.K x) :
    Through s.e (interior (Pin.cage e.K)) 0 x s.P :=
  let h := ht.enclosed.stays s.P
  ⟨h.lives, fun t hu =>
    preimage_interior_subset_interior_preimage continuous_sp (h.mem t hu)⟩

/-! ## The two footprints -/

def spanE : Set (V 4) :=
  {x | rad (sp x) ∈ Ioo 0.123 0.196}

section
omit [SiteCore] [SiteData]

lemma openE : IsOpen spanE :=
  isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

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

omit [SiteData] in
lemma Legit.span [HeaderWorld] (h : Legit e) : Pin.cage e.K ⊆ spanE :=
  (h.farm.pinZone.sub).trans fun _ hx =>
    ⟨lt_of_lt_of_le (by norm_num [World.rim]) hx.1,
      lt_of_le_of_lt hx.2 (by norm_num [World.stop])⟩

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

lemma regE : Hb.MetricOn e.θ.display spanE s.site.e :=
  hs.reg openE .e fun _ hx =>
    hs.posture.header.base.sliced_e (le_trans (by norm_num) hx.1.le)

lemma protected_cover [HeaderWorld] : KeyCover e s := by
  have hi x (hx : x ∈ keyhole) : sp x ∈ Ha.ki :=
    le_trans (show rad _ ≤ 0.130 from le_of_lt hx) (by norm_num)
  have he x (hx : x ∈ spanE) : sp x ∈ Ha.ke s.cap := by
    rw [hs.cap]; exact Ioo_subset_Icc_self hx
  have ei x (hx : x ∈ keyhole) : s.site.i =ᶠ[𝓝 x] s.I :=
    (openI.eventually_mem hx).mono fun _ hy => hs.mantle.i _ (hi _ hy)
  have ee x (hx : x ∈ spanE) : s.site.e =ᶠ[𝓝 x] s.E :=
    (openE.eventually_mem hx).mono fun _ hy => hs.mantle.e _ (he _ hy)
  have sub := hs.legit.span
  exact ⟨fun _ => hi _, fun _ hx => he _ (sub hx), ei, fun _ hx => ee _ (sub hx),
    reg_congr hs.regI ei, fun _ hx => reg_congr hs.regE ee _ (sub hx)⟩

end Story

/-! ## Duality -/

variable {s : Console e.θ}

omit [SiteCore] [SiteData] in
lemma KeyCover.eqE {s : Show e.θ} (h : KeyCover e s) :
    EqOn s.site.e s.E (interior (Pin.cage e.K)) :=
  fun _ hx => (h.agreeE _ (interior_subset hx)).eq_of_nhds

section
variable [HeaderWorld] [Pin.CongrAPI] [Hb.MarkAPI]

lemma dual (hs : Story e laser s.toShow) (hp : Function.Periodic s.I (tx s.P 0))
    (hj : s.cmd.job = e.job s.site.P)
    (hz : ∀ i, i ∉ s.cmd.job.keys → s.cmd.knobs i = 0)
    (hw : s.cmd.kit.Works s.cmd.job e.θ.S)
    (ha : s.cmd.kit.Accepts s.cmd.job keyhole s.site.i s.cmd.knobs s.cmd.slip)
    (hr : s.cmd.kit.source s.cmd.job s.site.i = s.site.shell.red 0)
    (hd : e.pinned = true → s.cmd.device.Armed s.site.e s.site.P 1 (Pin.cage e.K))
    (ho : e.pinned = true → 0 < s.cmd.device.shape s.site.e s.site.P) :
    Stereo e s := by
  rw [← hs.period] at hj
  have hc : ContDiff ℝ s.cmd.job.loss s.site.i :=
    hj.symm ▸ (pullback (hs.cd_loss (P := s.P)) .i)
  have hf := hs.protected_cover
  obtain ⟨ha', hm⟩ := Hb.MarkAPI.localized hw ha (fun _ _ _ => hc.contDiffAt)
    (show Function.Periodic s.I _ from by rw [hj]; exact hp)
    (fun _ hx => (hf.agreeI _ (interior_subset hx)).eq_of_nhds)
  refine ⟨hj, hz, hw, ha, ha', hr, hm.source.symm.trans hr, hm, hd, ?_, ?_, ?_⟩ <;> rw [hs.period]
  · exact fun pin => (hd pin).congr hf.eqE
  · intro pin
    rw [← (hd pin).shape_eq hf.eqE]
    exact ho pin
  · exact fun pin => (hd pin).shot_eq hf.eqE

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

lemma stereo_keyed [HeaderWorld] [Pin.CongrAPI] [Pin.DeviceAPI] [Hb.MarkAPI]
    (hs : Story e laser s.toShow) (hm : SiteMarks e s.site) (hk : Keyed e s.site s.cmd)
    (hp : Function.Periodic s.I (tx s.P 0)) :
    Stereo e s ∧ Stereo.Zero e s := by
  have h := dual (s := s) hs hp hk.job hk.inactive hk.works (actual_accepts hk)
    (source_actual hk hm) (fun pin => (hk.centered pin).toArmed)
    (fun pin => (hk.centered pin).shape_pos (hk.tangent pin))
  have hf := hs.protected_cover
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha := h.accepts
    have he := h.agrees
    rw [hk.slip] at ha he
    exact Hb.MarkAPI.mount_congr hk.works hk.mounted ha he
  · intro pin
    rw [← h.state pin, hs.period]
    exact (hk.centered pin).congr hf.eqE
  · intro pin
    rw [← h.state pin, hs.period]
    exact (hk.tangent pin).congr hf.agreeE
  · intro n hn
    rw [← h.detune' hk.slip hn]
    exact hk.mounted.calibrated.zero n hn
  · intro r hr
    rw [← h.row hr, Cmd.row, hk.slip, hk.tilt]
    exact hk.mounted.calibrated.rows r hr
  · intro pin
    rw [← h.pin pin, Pin.Device.scale, (hk.centered pin).read_zero, zero_div]

lemma forge [Hb.MarkAPI] {p : Hb.Program}
    (hs : Story e laser s.toShow) (h : Stereo e s)
    (hp : s.site.program = playbill p s.site.shell s.cmd)
    (hd : e.pinned = true → s.cmd.device.Signed s.site.e s.site.P e.K)
    (hm : Keyed e s.site s.cmd → SiteMarks e s.site) :
    Rekey e s := by
  have read_zero (pin : e.pinned = true) (hz : s.outputs .pin = 0) :
      s.cmd.device.read s.site.e s.site.P = 0 := by
    rw [Pin.Device.read_eq_scale_mul (by rw [h.shape pin]; exact (h.shape_pos pin).ne'),
      h.pin pin, hz, zero_mul]
  refine ⟨h, fun hz pin => (hd pin).zero (read_zero pin hz), fun hu ht he hr hz => ?_⟩
  suffices k : Keyed e s.site s.cmd from ⟨k, hm k⟩
  refine ⟨h.job.trans (congrArg (fun x => e.job x) hs.period),
    hu, ht, h.inactive, h.works, ?_,
    fun pin => ⟨h.armed_actual pin, rfl, read_zero pin (hz pin)⟩,
    fun pin => (hd pin).zero (read_zero pin (hz pin))⟩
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
  refine (Hb.MarkAPI.tendsto_update h.keyed₀.works h.keyed₀.mounted h.tendsI h.knobs).congr' ?_
  filter_upwards [h.program, h.kit, h.job] with _ hp hk hj
  rw [hp, playbill, hk, hj]

lemma accepts [HeaderFace] [Hb.MarkAPI] :
    Ev (t.cmd.kit.Accepts t.cmd.job keyhole t.site.i t.cmd.knobs t.cmd.slip) := by
  filter_upwards [Hb.MarkAPI.eventually_accepts h.keyed₀.works
    (actual_accepts h.keyed₀) h.tendsI h.knobs h.slip, h.kit, h.job] with _ ha hk hj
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

lemma east_tends {U} (ho : IsOpen U) (hs : U ⊆ spanE) :
    BaseLimit uf (fun _ => t.site.e) s.site.e U ∧
    TendsCOn 2 uf (fun _ => t.site.e) s.site.e U := by
  have ht : TendsCOn 2 uf (fun _ => t.site.e) s.site.e U := fun x _ =>
    (Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.high .e x (mem_univ x)).of_le (by
      exact Nat.cast_le.mpr (le_trans (by decide : 2 ≤ 4) h.story₀.legit.display_ge))
  refine ⟨⟨ho, fun x hx => (h.story₀.regE x (hs hx)).1, ?_, fun x hx =>
    (ht x hx).of_le bot_le⟩, ht⟩
  intro x hx
  filter_upwards [tendsto_fst.eventually h.story,
    tendsto_snd.eventually (ho.eventually_mem hx)] with _ hy hz
  exact (hy.regE _ (hs hz)).1

lemma eastern [HeaderWorld] [Pin.DeviceAPI] [Pin.SignAPI] :
    Ev (e.pinned = true → t.cmd.device.Signed t.site.e t.site.P e.K ∧
      t.cmd.device.Armed t.site.e t.site.P 1 (Pin.cage e.K) ∧
      0 < t.cmd.device.shape t.site.e t.site.P) := by
  have plus (V) (ho : IsOpen V) (hs : V ⊆ spanE) :=
    plus_of_tends (h.east_tends ho hs).1 (h.east_tends ho hs).2
  have setups : Ev (Pin.Setup t.site.e t.site.P e.K) :=
    h.story.mono fun hs => hs.posture.header.pinSetup
  have sub := h.story₀.legit.span
  have hp : Tendsto (fun _ : UIdx => t.site.P) uf (𝓝 s.site.P) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm h.shells.same_P)
  refine eventually_imp_distrib_left.mpr fun pin => ?_
  have hc := h.keyed₀.centered pin
  have ht := h.keyed₀.tangent pin
  have hl := plus _ isOpen_interior (interior_subset.trans sub)
  filter_upwards [h.device,
    hc.signed h.story₀.posture.header.pinSetup ht setups hp sub (plus _ openE (subset_refl _)),
    (hc.toArmed.persists hl hp tendsto_const_nhds).1,
    (hc.toArmed.persists_shape hl hp).2.eventually (lt_mem_nhds (hc.shape_pos ht))]
    with _ hd hs ha ho
  rw [hd]
  exact ⟨hs, ha, ho⟩

variable [HeaderFace] [Hb.MarkAPI] [SiteContinuation]

lemma marks : Ev (Keyed e t.site t.cmd → SiteMarks e t.site) := by
  refine ev_imp.mpr fun hk => h.marks₀.strong h.story₀.posture.header
    ⟨h.shells, h.dirty, h.bill, fun x hx =>
      (h.high x hx).of_le (Nat.cast_le.mpr h.story₀.legit.loss_le), ?_⟩
  filter_upwards [hk] with _ hk
  rw [← hk.job]
  exact Hb.MarkAPI.mounted hk.works hk.mounted

lemma transfer [Frame.ReadingAPI] [HeaderStrong] [HeaderWorld] [Pin.DeviceAPI] [Pin.SignAPI]
    [Pin.CongrAPI] :
    Ev (Rekey e t) := by
  filter_upwards [h.story, h.periodic, h.program, h.accepts, h.source, h.eastern, h.marks,
    h.job, h.inactive, h.kit, h.shells.same_P]
    with _ hs hp hb ha hr he hm hj hz hk hP
  refine forge hs (dual hs hp ?_ hz ?_ ha hr (fun pin => (he pin).2.1) (fun pin => (he pin).2.2))
    hb (fun pin => (he pin).1) hm
  · rw [hj, show t.site.P = s.site.P from hP]
    exact h.keyed₀.job
  · rw [hk, hj]; exact h.keyed₀.works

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

variable [Hb.MarkAPI] [Pin.DeviceAPI]

public theorem makeKey [HeaderWorld] [HeaderStrong] [SiteContinuation] [Frame.ReadingAPI]
    [Pin.SignAPI] [Pin.CongrAPI] : KeyAPI where
  make := make
  exists_keyed hs hm ht := by
    obtain ⟨c, hc, _⟩ := make hm.marked hs.cd_loss ht
      (aperture hs hm) (subset_refl _) (fun pin => through (ht pin)) (subset_refl _)
    exact ⟨c, hc⟩
  playbill_self h := Hb.MarkAPI.update h.mounted.represents
  cover hs := hs.protected_cover
  stereo := stereo_keyed
  drift h := ⟨h.bill, h.transfer⟩

public theorem makeKeyReady [Hb.Skill] [Hb.BuildMarkAPI] : KeyReady where
  exists_ready {e _ _ _} hs hm ht := by
    obtain ⟨_, _, hk, hr⟩ := Hb.BuildMarkAPI.build hm.marked (reg_marks hs.cd_loss)
      (aperture hs hm) e.θ.S
    obtain ⟨c, hc, _, _, he, hv⟩ :=
      install hk ht (subset_refl _) (fun pin => through (ht pin)) (subset_refl _)
    exact ⟨c, hc, by rw [he,hc.job]; exact hr, hv⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.makeKey SmoothBranching.Stab.makeKeyReady

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
