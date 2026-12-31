module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Broadcast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskHem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Congr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Protecting the moved marked paths

At a tuned output of the arc we have a system of markings for
the smooth air field. First, the marked source coincides with the
known red track: the latter solves the ray equations even for this
field, and we have smooth convergence.

Next we establish the needed agreement window. See `Green` for
the geometric mechanism (transversality, also for moving systems).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Ultra.Grow

open Filter Set Ultra
open Wedge Ray EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology ContDiff FastInstances

open Booth (cmd)
open Bichar
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

lemma fixed_unique [Frame.ReadingAPI] {j : Hb.Job} {U : Set (V 4)}
    {x y : Hy Bichar.Phase} {g : Hy Met} {g₀ : Met} {k r q}
    (ht : Hb.TendsMetric j 2 U uf @g g₀) (hr : Frame.Red k j.P g₀ q r)
    (hu : ∀ t, Frame.point g₀ q t ∈ U)
    (hx : Near (𝓝 q) x) (hy : Near (𝓝 q) y)
    (hx' : Ev (Frame.Fixed j.P g x)) (hy' : Ev (Frame.Fixed j.P g y)) :
    Ev (x = y) := by
  have d := ht.dummy le_rfl (0 : ℝ)
  have f : Frame.Follow k 2 uf (fun _ _ => j.P) (fun _ _ => g) (fun _ _ => y)
      (fun _ => j.P) (fun _ => g₀) (fun _ => q) (0 : ℝ) :=
    ⟨⟨d.periodic, d.eventuallyPeriodic, tendsCAt_const tendsto_const_nhds⟩,
      hr.facts.present, fun _ _ => d.plot _ (hu _), .of_forall fun _ => hr.toFixed,
      tendsto_fst.eventually hy', continuousAt_const, hy.tendsto.comp tendsto_fst⟩
  obtain ⟨C, hc⟩ := (f.facts le_rfl).residual
  filter_upwards [(tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds hx.tendsto)).eventually hc, hx']
    with i hd hx
  have : dist x y ≤ C * dist x (pRay g 0 x j.P) := hd.2
  rw [hx.fixed] at this
  simpa using this

lemma trace [Frame.ReadingAPI] {g g' : Met} {P k r} {s : ℝ → Frame.Slot k} {U : Set (V 4)}
    (ha : Frame.Aligned P g r s)
    (hm : ∀ t, (s t).pt t ∈ U) (he : ∀ x ∈ U, g' =ᶠ[𝓝 x] g) :
    Frame.Fixed P g' (Frame.seam s) ∧
    ∀ t, (pRay g' 0 (Frame.seam s) t).1 = (s t).X 0 := by
  have h := ha.facts
  have ht (t) : Through g U 0 (Frame.seam s) t :=
    ⟨h.red.facts.lives _, fun u _ => show Frame.point _ _ _ ∈ U from h.pt u ▸ hm u⟩
  have eq (t) := congrArg normed ((ht t).congr he).2
  exact ⟨⟨((ht P).congr he).1.lives, (eq P).trans h.red.fixed⟩, fun t =>
    congrArg Prod.fst ((eq t).trans (h.pRay_eq t).symm)⟩

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]
    [Piano] [Fill.Rim] [Fill.Data] [Next.West] [Tracks] [CutD] [FixM] [Next.East] [Door]
    {e : Cal.Env}

def cast (a : AirRoll e) (p : Hy (Cue e)) : Hy Cast :=
  ⟨canvas a p, script a p⟩

namespace Capture
variable {a : AirRoll e} {p : Hy (Cue e)} (h : Capture e a p)
include h
local notation "g" => canvas a p
local notation "w" => screen a p

local notation "pr" => script a p
local notation "g₀" => Cal.Site.i (baseSite e)
local notation "b" => cast a p

lemma germ :
    Ev (∀ x ∈ w, g =ᶠ[𝓝 x] Ha.met (run e p).u) := by
  filter_upwards [h.aperture.isOpen, h.agrees] with i ho he x hx
  rw [← ho.interior_eq] at hx
  exact (isOpen_interior.eventually_mem hx).mono fun _ hx => he.metEq hx

lemma job_key : (cmd e).job.c = e.circuit := by rw [h.job_eq]; rfl

variable [Cal.HeaderFace] [KeyAPI] [Hb.MarkAPI]

lemma tends_air :
    Hb.TendsMetric (cmd e).job (cmd e).job.loss (interior keyhole) uf (fun _ => g) g₀ := by
  have c := h.locked.tendsMetric (h.marked_approach h.disk) (h.mounting.mono fun h => h.periodic)
  refine ⟨?_, ?_, c.sliced, ?_, c.eventuallyPeriodic⟩
  · exact fun x hx => (c.tends _ hx).congr (.of_forall fun _ => rfl)
      (h.toStory.cover.agreeI _ (interior_subset hx)).symm
  · exact fun x hx => (c.base _ hx).congr (h.toStory.cover.agreeI _ (interior_subset hx))
  · rw [h.job_P]
    exact h.aligned.periodic_g

lemma script_near : Near (𝓝 (baseSite e).program) pr :=
  Hb.MarkAPI.tendsto_update h.locked.works h.keyed.mounted h.tends_air (h.knobs_near h.disk)

lemma script_tail :
    Hb.ProgramBundle (job e) uf (fun _ => g) (fun _ => pr) (baseSite e).program ∧
    Ev (Hb.SpinOK (job e) g pr) := by
  rw [← h.job_eq]
  obtain ⟨ht, hs⟩ := Hb.MarkAPI.tail h.locked.works h.keyed.mounted h.tends_air
    (h.knobs_near h.disk) (h.mounting.mono fun h => h.mounted)
  refine ⟨ht, hs ?_⟩
  rw [h.job_eq, job, h.period_eq]
  exact h.marks.spin

lemma marked : Ev (Hb.IsMarked (job e) g pr) :=
  h.job_eq ▸ h.mounting.mono fun h => h.marked

variable [Hb.GraphPersistenceAPI]

lemma ray_marks : Ev (Hb.RayMarks e.circuit (P e) g pr) :=
  h.marked.mono fun h => h.rayMarks

omit [Hb.GraphPersistenceAPI] in
lemma tends_canvas {n : ℕ} (hn : n ≤ 100) :
    Hb.TendsMetric (job e) n (interior keyhole) uf (fun _ => g) g₀ :=
  h.job_eq ▸ h.tends_air.of_le (by unfold Hb.Job.loss; omega)

variable [Hb.DAGAPI] [Hb.EndAPI]

lemma renew : (initial e).Renew e.circuit (P e) (width e) b := by
  have c := h.tends_canvas (show 2 ≤ 100 by decide)
  refine h.setup.renew h.ray_marks c.eventuallyPeriodic h.script_near h.script_tail.1 ?_
  intro z hz _
  have hk : z ∈ interior keyhole :=
    open_keyhole.interior_eq.ge (h.keyhole_green (.inl hz))
  refine ⟨c.tends _ hk, ?_⟩
  filter_upwards [tendsto_fst.eventually h.mounting,
    tendsto_snd.eventually (isOpen_interior.eventually_mem hk)] with i hm hx
  exact hm.regular hx

variable [Frame.ReadingAPI]

local notation "f" => Take.frame (Run.toTake (run e p))

omit [KeyAPI] [Hb.MarkAPI] [Hb.GraphPersistenceAPI] in
lemma ray_trace :
    Ev (Frame.Fixed (P e) g (Frame.seam f) ∧
      ∀ t, (pRay g 0 (Frame.seam f) t).1 = (f t).X 0) := by
  have hm : Ev (∀ t, (f t).pt t ∈ w) :=
    ev_forall.mpr (h.tip_window h.disk)
  filter_upwards [h.align h.disk, h.germ, hm] with i ha he hm
  exact trace ha hm he

lemma source : Ev ((pr).source = Frame.seam f) := by
  refine fixed_unique (h.tends_canvas (by decide)) h.aligned.facts.red ?_ ?_ ?_
    (h.ray_marks.mono fun h => ⟨h.red_lives, h.red_fixed⟩)
    (h.ray_trace.mono fun h => h.1)
  · intro t
    rw [← h.aligned.facts.pt]
    change ((show0 e).frame t).pt t ∈ _
    exact open_keyhole.interior_eq.ge (h.keyhole_green
      (by rw [Frame.Slot.pt, h.red_at]; exact h.valid.contains t))
  · rw [h.seam]
    change Near (𝓝 ((baseShell e).sheet.phase _ _)) _
    rw [← h.setup.source]
    exact (Hb.Program.tendsto_iff.mp h.script_near).2.2.2
  · exact (Near.const _).trans_dist (near_zero_iff.mpr (by
      simp only [dist_eq_norm']
      exact (h.seam_close h.disk).strict (by ugrow [])))

lemma tracks : Ev (∀ t, (b).pos t = (f t).X 0) := by
  filter_upwards [h.source, h.ray_trace] with i hs ht t
  rw [← hs] at ht
  exact ht.2 t

lemma covered :
    Ev ((b).green e.circuit (P e) (width e) ⊆ w) := by
  simp only [← disjoint_compl_right_iff]
  refine (h.aperture.grazes h.toFloorPlan).disjoint (r := (b).pos)
    h.red_continuous ?_ ?_ h.pos ?_
  · intro t₀ t _
    have eq : Ev (‖(b).pos t - (red e t).1‖ = ‖(f t).X 0 - (red e t).1‖) :=
      h.tracks.mono fun ht => by rw [ht]
    have c : ‖(f t).X 0 - (red e t).1‖ ≲ pulse.σ := h.near_line h.disk t
    ugrow [eq, c, σ_a]
  · rw [← h.initial_red]
    exact fun _ _ _ ht hx => (h.renew.clear_green ht hx).mono (fun _ => Or.inl)
  · exact (h.renew.mark.and h.aperture.echo).mono fun h =>
      h.1.greenEcho.inter h.2.compl

lemma protects : Ev (Hb.protectedRays e.circuit g pr ⊆ w) :=
  h.covered.mono fun hx => (Cast.protects (a := b) (fun _ => h.setup.width_nonneg)).trans hx

end Capture

/-! ## Transfer to a header

From here we work with actual geometry, after the header (including
weak-compared fake) has been built.
-/

open Cal Geometry

def actual (e : Env) (p : Hy (Cue e)) : Hy Cyl.Fabric :=
  Ha.plant (baseSite e).g (show0 e).u (show0 e).v (run e p).u (run e p).v

structure Landing (e : Env) (a : AirRoll e) (p : Hy (Cue e)) (s : Hy Shell)
    (c ci ce : Hy Corr) : Prop extends Capture e a p where
  actual : Ev (s.g = Optics.actual e p)
  limit : HeaderLimit e.farm (Cal.cap true) s c ci ce (baseShell e)
  tangency : e.pinned = true → ∃ z, Pin.Tangency (baseShell e).e (baseShell e).P e.farm.K z ∧
    PinPlus s.e ce (baseShell e).e (baseShell e).P z
  mantled : Ev (Ha.Mantle (show0 e).cap s.g (run e p).u (run e p).v)
  display_cd : Ev (Cyl.IsCd e.θ.display s.g)
  witness : Ev (Render.Witness (Cyl.cut 0.196) s.g)
  reserves : Reserves s (Optics.port e)
  lite : ∃ U, shell 0 Sector.R ⊆ U ∧ Lite uf (fun _ => s.i) (baseShell e).i U

def takeoff (a : AirRoll e) (p : Hy (Cue e)) (s : Hy Shell) : Hy (Show e.θ) :=
  ⟨run e p, ⟨s, script a p⟩⟩

namespace Landing
variable {a : AirRoll e} {p : Hy (Cue e)} {s : Hy Shell} {c ci ce : Hy Corr}
    (h : Landing e a p s c ci ce)
include h
local notation "g" => canvas a p
local notation "w" => screen a p
local notation "pr" => script a p
local notation "g₀" => Cal.Site.i (baseSite e)
local notation "b" => cast a p

lemma period_shell : Ev (P e = s.P) :=
  h.limit.same_P.mono fun hp => h.period_eq.trans hp.symm

variable [HeaderFace]

lemma poles :
    Hb.MovesPoles (P e) (baseShell e).src (baseShell e).sink uf
      (fun _ => s.i) (fun _ => s.sheet) (fun _ => s.src) (fun _ => s.sink) where
  poles := (h.period_shell.and h.limit.header).mono fun ⟨hp, hh⟩ =>
    hp.symm ▸ ⟨hh.ns, hh.periodic_src, hh.periodic_sink⟩
  src_zero := by simpa using (h.limit.tracking.zero.src 0 0 (.const _)).tendsto
  sink_zero := by simpa using (h.limit.tracking.zero.sink 0 0 (.const _)).tendsto

lemma per : Ev (Function.Periodic s.i (tx (P e) 0)) :=
  (h.period_shell.and h.limit.header).mono fun ⟨hp, hh⟩ =>
    hp.symm ▸ hh.frame_red.periodic

lemma neighbor :
    Hb.GraphNeighbor (P e) Sector.R g₀ (sheet e) s.i s.sheet where
  base := h.setup.dag.setup
  setup := (h.period_shell.and h.limit.header).mono fun ⟨hp, hh⟩ =>
    hp.symm ▸ ⟨hh.setting, _, hh.gentle⟩
  comparison := by
    refine .inl ⟨h.lite, ci, _, ?_, ?_, h.limit.weak_i, ?_, h.limit.tracking.zero.tracks⟩
    · simp [sp_add]
    · intro t x _
      have hb : (sheet e).r t x ∈ Ioo e.farm.rho 0.14 :=
        Ioo_subset_Ioo (h.header.farm.rho_lt.le.trans (by norm_num)) (by norm_num)
          (h.header.front.band t x)
      simpa [Sheet.phase_fst, rad_smul, abs_of_pos (h.header.farm.rho_pos.trans hb.1)] using hb
    · exact (h.period_shell.and h.limit.tracking.cycle.periodic).mono fun ⟨hp, he⟩ =>
        hp.symm ▸ he

variable [KeyAPI]

omit [HeaderFace] in
lemma matches_germ : Ev (∀ x ∈ w, g =ᶠ[𝓝 x] s.i) := by
  filter_upwards [h.germ, h.mantled, h.aperture.sub] with i hg hm hw x hx
  exact (hg x hx).trans ((open_keyhole.eventually_mem (hw hx)).mono fun _ hy =>
    (hm.i _ (h.toStory.cover.west hy)).symm)

variable [Hb.MarkAPI]

lemma high {x} (hk : x ∈ keyhole)
    (hm : ∀ᶠ z : UIdx × V 4 in uf ×ˢ 𝓝 x, letI : UIdx := z.1; z.2 ∈ w) :
    TendsCAt 65 uf (fun _ => s.i) g₀ x := by
  refine ((h.tends_canvas (show 65 ≤ 100 by decide)).tends _ (open_keyhole.interior_eq.ge hk)).congr ?_ .rfl
  exact ((tendsto_fst.eventually h.matches_germ).and hm).mono fun _ ⟨hg, hx⟩ => (hg _ hx).eq_of_nhds

variable [Hb.EndAPI]

lemma bridges_high (n) (hn : n ∈ e.circuit.nodes) :
    Hb.BridgeHigh (P e) g₀ ((baseSite e).program.bridge n) s.i := by
  refine ⟨reserve e, ⟨(h.setup.dag.closedRay hn).complete _,
    fun _ _ => h.open_reserve.interior_eq.ge (h.bridge_reserve (Cast.bridge_mem hn))⟩, ?_⟩
  exact fun _ hx => h.high (h.keyhole_of (h.reserve_gap (subset_closure hx)))
    (h.aperture.margin h.toFloorPlan (subset_closure hx))

lemma hits [PortAPI] : Ev (Hits e.farm e.circuit s pr) := by
  obtain ⟨U, hs, hl⟩ := h.lite
  refine h.web.transfer h.limit.ports h.reserves h.script_near ?_ hl
  intro n hn t
  refine ⟨(h.setup.dag.closedRay hn).complete _, fun u _ => hs ⟨rad_nonneg _, ?_⟩⟩
  exact (h.rad_lt (h.setup.dag.inside _ hn u).le).le.trans
    (by norm_num [Geometry.Sector.R])

variable [Hb.DAGAPI]

omit [Hb.EndAPI] in
lemma logic :
    Hb.LogicStrong e.circuit g₀ (sheet e) (baseSite e).program s.i := by
  intro i hi he t ht
  have hg : tx t ((baseSite e).program.along g₀ (Hb.inCord i) t).1 ∈ green e :=
    .inl (Cast.SetUp.input_green (a := initial e) hi ht)
  refine (h.high (h.keyhole_green hg) ((eventually_prod_near (· ∈ w)).mpr ?_)).of_le (by decide)
  intro x hx
  by_contra hn
  have hh := h.tangent_green ⟨(h.aperture.flare (.inl hg) hx (ev_not.mpr hn)).shadow hx, hg⟩
  have o := h.setup.behavior hi
  refine o.avoids he (o.through ht).lives ?_
  simp [Ray.source] at hh
  exact hh

variable [Hb.GraphPersistenceAPI] [Frame.ReadingAPI]

lemma mark :
    Ev (Hb.IsMarked (job e) s.i pr ∧ Hb.SpinOK (job e) s.i pr) := by
  filter_upwards [h.marked, h.script_tail.2, h.mounting, h.protects, h.matches_germ, h.per]
    with i hm hs hl hp he hper
  obtain ⟨hm, f, -⟩ := Hb.MarkAPI.congr hm
    (fun _ _ => by rw [← h.job_eq]; exact hl.cd _) hper
    (fun x hx => he _ (hp hx))
  exact ⟨hm, f hs⟩

lemma geometry :
    Ev (Hb.MarkedGeo e.circuit (P e) Sector.R s.i s.sheet s.src s.sink pr ∧
      Hb.ClearCrossing e.circuit (P e) s.i s.sheet pr) := by
  have hb : Hb.IsMarked (job e) g₀ (baseSite e).program :=
    by rw [job, h.period_eq]; exact h.marks.marked
  obtain ⟨g', c'⟩ := h.setup.move_high hb.boxed h.neighbor h.poles
    (Hb.MovesMarks.of_marked h.script_near (h.mark.mono fun h => h.1)) h.bridges_high
  exact g'.geo.and (c' (by rw [h.period_eq]; exact h.marks.crossing) h.logic)

lemma site_marks [PortAPI] : Ev (SiteMarks e ⟨s, pr⟩) := by
  filter_upwards [h.mark, h.geometry, h.hits, h.period_shell] with i hm hg hh hp
  rw [job, hp] at hm
  rw [hp] at hg
  exact ⟨hm.1, hm.2, hg.1, hg.2, hh⟩

lemma tracks_color :
    Ev ((∀ t, tx t (s.red t).1 ∈ w) ∧
      (∀ n ∈ e.circuit.nodes, ∀ t, (pRay s.i 0 ((pr).bridge n) t).1 = (b).bridge n t)) := by
  filter_upwards [h.covered, h.matches_germ, h.geometry, h.limit.header, h.marked]
    with i hc he hg hh hm
  have ray {x} (hr : ∀ t, Lives g 0 x t)
      (hw : ∀ t, tx t (pRay g 0 x t).1 ∈ w) (t) :
      pRay s.i 0 x t = pRay g 0 x t := by
    have ht : Through g w 0 x t := ⟨hr t, fun u _ => hw u⟩
    exact congrArg normed (ht.congr (fun _ hm => (he _ hm).symm)).2
  refine ⟨fun t => ?_, fun n hn t =>
    congrArg Prod.fst (ray ((Hb.MarkAPI.paths hm).bridgeLives _ hn)
      (fun _ => hc (Cast.sub (Cast.bridge_mem hn))) t)⟩
  rw [← hh.pRay_red 0, show s.red 0 = (pr).source from hg.1.source.symm,
    ray (Hb.MarkAPI.paths hm).sourceLives (fun _ => hc Cast.red_mem)]
  exact hc Cast.red_mem

variable [Stage] [HemAPI]

lemma hem_site (hb : Bare e false (show0 e))
    (he : e.crease = false →
      EdgeTracking s.e ce (baseShell e).e (baseShell e).P World.rim World.stop) :
    Ev (Hem e true (takeoff a p s)) := by
  refine HemAPI.laser hb h.limit (.of_forall ⟨rfl, rfl, rfl⟩) (h.frame_slip h.disk) ?_ he
  intro n hn t
  obtain ⟨k, t₀, ht⟩ := adjustTime h.pos t
  have c := h.renew.tends_bridge (t₀ := t₀) hn
  have hn₁ : Near (𝓝 ((initial e).bridge n t₀))
      ((initial e).bridge n t) :=
    (ht.map_nhds c.contDiffAt.continuousAt).congr (.of_forall (h.renew.bridge_period hn |>.int_mul _ _))
  have hn₂ : Near (𝓝 ((initial e).bridge n t₀)) (pRay s.i 0 ((pr).bridge n) t).1 :=
    (c.tendsto_apply ht.tendsto).congr' (by
      filter_upwards [h.renew.mark, h.tracks_color] with i hm ht
      exact ((hm.bridge_period hn).int_mul _ _).trans (ht.2 n hn t).symm)
  have ht := (hn₂.sub hn₁).norm
  rw [sub_self, norm_zero] at ht
  change ‖(pRay s.i 0 ((pr).bridge n) t).1 - (initial e).bridge n t‖ ≺₀ 1
  ugrow [near_zero_iff.mp ht]

lemma story_site [SiteIntro] [SiteAssets] [WindLaw] [TipAPI] :
    Ev (Story e true (takeoff a p s)) := by
  have hw : Ev s.Winds := by
    refine h.limit.winds (fun _ => (h.tends_canvas (show 2 ≤ 100 by decide)).tends _
      (open_keyhole.interior_eq.ge (h.keyhole_green (h.valid.contains _)))) ?_
      h.good.winds
    exact (h.tracks_color.and h.matches_germ).mono fun h t => h.2 _ (h.1.1 t)
  have ht : Ev (takeoff a p s).Tip := HemAPI.tips h.toStory (h.frame_slip h.disk)
  filter_upwards [h.period_shell, h.limit.header, hw, h.display_cd, h.mantled, h.align h.disk, ht]
    with i hp hh hw hd hm ha ht
  exact TipAPI.make h.legit h.cap hp (Posture.of_header hh hw (by simp)) hd hm ha ht

end Landing

/-! ## Pin and completion -/

omit [SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit] [Booth] [Keys] [Keys.Index] [Album.Base]
    [Piano] [Fill.Rim] [Fill.Data] [Next.West] [Tracks] [CutD] [FixM] [Next.East] [Door] in
lemma pin_tangency [Pin.RootsAPI] [HeaderWorld]
    {φ : Farm} {r} {s : Shell} {D : Pin.Device} (hh : Header φ r s)
    (hd : D.Centered s.e s.P (Pin.cage φ.K) (D.state s.e s.P)) :
    Pin.Tangency s.e s.P φ.K (D.state s.e s.P) := by
  have e : Bichar.ray s.e 0 (D.state s.e s.P) s.P = D.state s.e s.P := by
    rw [hd.endpoint_state, hd.read_zero, zero_smul, add_zero]
  have m : mult s.e 0 (D.state s.e s.P) s.P = 1 := by
    rw [mult, e, hd.unit_state, one_div, inv_one]
  refine (hh.healthy.crossing.cases_up
    ⟨Pin.Root.of_shot hh.P_pos hh.pinSetup.period ?_ ?_, m.le⟩).resolve_left
    (fun h => h.lt.ne m)
  · exact hd.path_state.mono interior_subset
  · rw [pRay, e, normed_eq hd.unit_state]

class LandingAPI [Requested] : Prop where
  land {e : Env} {a : AirRoll e} {p : Hy (Cue e)} :
    Requested.valid e → Capture e a p → ∃ s c ci ce, Landing e a p s c ci ce

variable [Pin.CongrAPI] [KeyAPI] [HeaderFace] [MR.Optics]

lemma Landing.centered {a : AirRoll e} {p : Hy (Cue e)} {s : Hy Shell} {c ci ce : Hy Corr}
    (h : Landing e a p s c ci ce) (pe : e.pinned = true) :
    Ev ((cmd e).device.Centered s.e s.P (Pin.cage e.K) ((cmd e).device.state s.e s.P)) := by
  filter_upwards [h.pins pe h.disk, h.null, h.period_shell, h.mantled] with i hd hn hp hm
  rw [← hp]
  have z : (cmd e).device.scale (Ha.met (run e p).v) (P e) = 0 :=
    hn .pin ((pin_mem_board ..).mpr (h.keyed.pinned.trans pe))
  have d : (cmd e).device.Centered (Ha.met (run e p).v) (P e) (Pin.cage e.K) _ :=
    ⟨hd.armed.mono (pinMask_sub e), rfl, by rw [Pin.Device.read_eq_scale_mul hd.shape.ne', z, zero_mul]⟩
  have d' := d.congr (show EqOn _ s.e _ from fun _ hx =>
    (hm.e _ (h.toStory.cover.east (interior_subset hx))).symm)
  exact ⟨d'.toArmed, rfl, d'.read_zero⟩

variable [Hb.MarkAPI] [Hb.GraphPersistenceAPI] [Frame.ReadingAPI] [Hb.DAGAPI] [Hb.EndAPI]
    [Stage] [HemAPI] [SiteIntro] [SiteAssets] [WindLaw] [TipAPI]
    [PortAPI] [Pin.RootsAPI] [HeaderWorld] [EdgeTransfer]

lemma Landing.readback {a : AirRoll e} {p : Hy (Cue e)} {s : Hy Shell} {c ci ce : Hy Corr}
    (h : Landing e a p s c ci ce)
    (hs : Bare e false (show0 e)) :
    Ev (Readback e a p ⟨s, script a p⟩) := by
  have he (hc : e.farm.crease = false) :
      EdgeTracking s.e ce (baseShell e).e (baseShell e).P World.rim World.stop := by
    by_cases u : e.pinned = false
    · exact (h.limit.edgeRepeat.repeating.strict (h.limit.seed.world.unpinned u).strict).2
    have pe : e.pinned = true := by simpa using u
    obtain ⟨z, hz, hplus⟩ := h.tangency pe
    refine h.limit.edgeRepeat.repeating.tracking h.limit.seed.farm.pinZone
      (hc ▸ h.limit.seed.healthy) hz hplus ?_
    filter_upwards [h.limit.same_P, h.limit.header, h.centered pe] with i hp hh hd
    rw [← hp]
    exact ⟨_, (pin_tangency hh hd).toUp⟩
  have hd : Ev (e.pinned = true →
      (cmd e).device.Centered s.e s.P (Pin.cage e.K) ((cmd e).device.state s.e s.P)) := by
    by_cases pe : e.pinned = true
    · exact (h.centered pe).mono fun hc _ => hc
    · exact .of_forall fun p => (pe p).elim
  filter_upwards [h.protects, h.limit.same, h.actual, h.story_site, h.hem_site hs he, h.witness,
    h.site_marks, hd]
    with i hc hp ha hs hh hw hm hd
  exact ⟨by rw [h.job_key]; exact hc, hp, ha, rfl, hs, hh, hw, hm, hd,
    fun p => pin_tangency hs.posture.header (hd p)⟩

theorem makeReadbackAPI [StoryAPI] [Requested] [RenderBaseAPI] [LandingAPI] : ReadbackAPI where
  read he h :=
    let ⟨_, _, _, _, g⟩ := LandingAPI.land he h
    (g.readback (RenderBaseAPI.rendered he).bare).mono fun r => ⟨_, r⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeReadbackAPI

open Cal Ray Port.Control

/-! ## Input briefing, using the site bridge -/

section Plan

attribute [local instance] makeThreats makeBooth

theorem makeBriefing [Base] [SiteCore] [SiteData] [Layout] [Layout.Suit]
    [HeaderFace] [Hb.DAGAPI] [Stab.Stage] [Requested] [RenderBaseAPI]
    [StoryAPI] [SiteAssets] [PortAPI] [Hb.EndAPI] [Layout.World]
    [KeyAPI] [HeaderWorld] [SiteBridge] : Briefing where
  brief he := by
    have h := getPlan he
    obtain ⟨_, ht⟩ := h.good.heart.tangent
    exact h.setupBooth ht

end Plan

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeBriefing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
