module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak.Request
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.FramesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.BoostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.StrongMarks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The weak challenge: trials and conclusion

After the hinge tests, snapshot of a trial in the weak campaign
(Nm–p). We have reached an actual bridge on each node. On each socket
we now take the route threaded through its band: choose a background
ray with an endpoint displacement, then launch the matching actual flight.
Just as the two metrics are close in the limit at low order, these flights
also match in that limit (state **and phase value**); this is what we got
out of matching band labels.

Use the actual metric and these states and values to run low tests directly,
before having visible projections. Test endpoint hits separately. At the
first step there is not even a common meeting point at opposite sockets of
a link. At later steps we will solve visibility, exact high readings
and the rest of the placement conditions.

Here:

* snapshot launch, frame and knob bookkeeping
* continuity for motions (including high scores at valid snapshots)
* low limits, and rate and pair-position tests
* boosted jet estimates on sockets (band and pair kicks)
* boosted jet estimates on writes (red dynamical frame)
* convergence of high scores.

`Campaign.finish` closes all the testing steps; to defeat the barrier
there remains to prove that the maximal tag `Perfect` implies a full win.
The final section does this: in particular, we have prepared
exactly enough data (including local bridge tests from the band theory)
to invoke the continuation theorem for the bridge graph. We conclude
by assembling `Mirror.WeakLaw`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Graph continuation inputs from a header limit -/

section
namespace Cal.HeaderLimit
open SmoothBranching
open SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.Hb Set SmoothBranching.Ultra
variable [SiteCore] [HeaderFace]
  {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
  (h : HeaderLimit φ r s c ci s₀)
include h

lemma poles :
    MovesPoles s₀.P s₀.src s₀.sink uf (fun _ => s.i) (fun _ => s.sheet)
      (fun _ => s.src) (fun _ => s.sink) where
  poles := (h.same_P.and h.header).mono fun y => y.1 ▸ y.2.twoPoles
  src_zero := by simpa only [add_zero] using (h.tracking.zero.src 0 0 (.const _)).tendsto
  sink_zero := by simpa only [add_zero] using (h.tracking.zero.sink 0 0 (.const _)).tendsto

lemma neighbor {U} (sub : shell 0 Sector.R ⊆ U) (lite : Lite uf (fun _ => s.i) s₀.i U) :
    GraphNeighbor s₀.P Sector.R s₀.i s₀.sheet s.i s.sheet where
  base := h.seed.graphSetup
  setup := (h.same_P.and h.header).mono fun y => y.1 ▸ y.2.graphSetup
  comparison := by
    refine .inl ⟨⟨_, sub, lite⟩, ci, _, ?_, ?_, h.weak_i, ?_, h.tracking.zero.tracks⟩
    · simp only [mem_ofPred_eq, sp_add, sp_tx, add_zero, implies_true]
    · intro t x _
      have b := h.seed.front.band t x
      have lo := h.seed.farm.rho_lt.trans ((by norm_num : (1e-3 : ℝ) < _).trans b.1)
      have hi := b.2.trans (by norm_num : _ < (0.14 : ℝ))
      simp only [mem_ofPred_eq, Sheet.pt, sp_tx, h.seed.setting.valid.rad_phase]
      exact ⟨lo, hi⟩
    · exact (h.same_P.and h.tracking.cycle.periodic).mono fun y => y.1 ▸ y.2

end Cal.HeaderLimit
end

namespace Rig.Weak
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Weak

open SmoothBranching.Hb hiding Phase
open SmoothBranching.Bichar SmoothBranching.Code Mirror Cal SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff

variable {m : Brief} {d : Desk m}

/-! ## Frames under weak convergence -/

variable {ι : Type} {l : Filter ι}

lemma gateAt_emit {a : Gate} (ha : a.Emits) (g z e) :
    gateAt g z e a = logicEvent z a := ite_eq_right ha

lemma frames_weak [FramesAPI] {j : Job} {g : ι → Met} {g₀ : Met} {z z₀ e e₀}
    (hr : Frame.Present j.a j.P g₀ e₀)
    (hu : ∀ t, Frame.point g₀ e₀ t ∈ tube)
    (ok : FramesOK j g₀ z₀ e₀)
    (gate : ∀ a ∈ j.c.gates, gateAt g₀ z₀ e₀ a ∈ tube)
    (he : Tendsto e l (𝓝 e₀))
    (hl : Lite l g g₀ tube)
    (hg : ∀ t, TendsCAt 1 l g g₀ (Frame.point g₀ e₀ t))
    (hz : TendsKnobs j l z z₀) :
    TendsFrames j l g g₀ z z₀ e e₀ := by
  refine FramesAPI.weak hr he hu hl hg hz ?_ ok
  intro a ha
  obtain ⟨ga, em⟩ := j.c.mem_emitters.mp ha
  have hy := gate a ga
  rw [gateAt_emit em] at hy
  have ty : Tendsto (fun i => logicEvent (z i) a) l (𝓝 (logicEvent z₀ a)) :=
    tendsto_tx₄ (hz _ (j.mem_keys.mpr (.inr ga)))
      (tendsto_pi_nhds.mpr fun _ => hz _ (j.mem_keys.mpr (.inr ha)))
  exact ⟨(hl.regular _ hy).sliced,
    ((tendsto_id.prodMk ty).eventually (hl.eventually_regular _ hy)).mono fun _ h => h.sliced,
    (hl.metric _ hy).tendsto_apply ty⟩

lemma raw_col {j : Job} {z z₀} (hz : TendsKnobs j l z z₀)
    {a} (ha : a ∈ j.c.gates) :
    Tendsto (fun i => (rawFrame (z i) a).col 0) l (𝓝 ((rawFrame z₀ a).col 0)) :=
  tendsto_pi_nhds.mpr fun k => hz (.frame a k 0) (j.mem_keys.mpr (.inr ha))

lemma physical_christ {g : ι → Met} {g₀ : Met} {x}
    (hg : TendsCAt 1 l g g₀ x) (hs : Sliced (g₀ x)) :
    TendsCAt 0 l (fun i => Coord.christ (physical (g i))) (Coord.christ (physical g₀)) x := by
  have c : ContDiffAt ℝ 1 (fun y : V 4 => Real.exp (-2 * y 0)) x := by fun_prop
  have h : TendsCAt 1 l (fun i => physical (g i)) (physical g₀) x := c.tendsCAt.smul hg
  refine h.christ (by simp) ?_
  rw [physical, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hs.det_ne

/-! ## Trials -/

abbrev top (d : Desk m) := High.topJob d.j

lemma Base.job [SiteCore] (h : Base d) : (top d).Good :=
  h.works.choose_spec.job

lemma Base.pos [SiteCore] (h : Base d) : 0 < d.j.P := h.job.1

lemma Base.node [SiteCore] (h : Base d) {w} (hw : w ∈ m.c.sockets) :
    w.bridge m.c ∈ m.c.nodes :=
  h.job.valid.socket_bridge hw

def Take.shot (a : Take d) (w : Socket) : Thread.Shot d.kit d.j :=
  ⟨a.ref, a.x.offset w, a.g, a.G⟩

namespace Stage

variable (s : Stage d) (a : Take d)

def chart (b : Gate) :=
  s.b.recipe.chart a.ε b a.x.high
    (Coord.christ (physical a.g) (gateAt a.G a.ref.z (a.shell.red 0) b))
    (gateFrame a.G a.ref.z (a.shell.red 0) b)

/-- Reference knobs except where replaced for high tuning. -/
def knobs : Knob → ℝ
  | .special b => s.b.recipe.special b
  | .chart b k r => s.chart a b k r
  | .quotient b r => s.b.recipe.quotient a.ε b a.x.high r
  | p => a.ref.z p

def snap : Snap where
  g := a.G
  z := s.knobs a
  source := a.shell.red 0
  bridge n := (s.spring n).bridge a.g a.G
  state w := (s.thread w).state (a.shot w)
  anchor w := (s.thread w).anchor (a.shot w)

def sample := (s.snap a).sample (top d)

def program := (s.snap a).program (top d)

lemma stamp (w) : (s.snap a).time w = (s.thread w).stamp (a.shot w) := by
  change cordTime _ w.cord = cordTime _ w.cord
  cases w.cord <;> rfl

lemma lamp {b : Gate} (hb : b.Emits) :
    (s.snap a).gate b = a.ref.sample.gate b := by
  change gateAt _ _ _ b = gateAt _ _ _ b
  rw [gateAt_emit hb, gateAt_emit hb]; rfl

lemma fits : s.b.recipe.Fits a.ε a.x.high a.g (s.sample a) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

def miss : Miss m := fun w => (s.snap a).miss w
def low : Low m := fun r => (s.snap a).low (top d) r
def rate : Rates m := fun n => (s.snap a).rate (top d) n - d.j.d.rate n

-- shear test to be defined separately

def high : Peaks m := High.scores d.j a.ε (s.sample a)

/-! ## Launched trials -/

variable [SiteCore]

structure Settled : Prop extends s.Works where
  player : s.Player a
  zero : s.test a = 0

structure Launched : Prop extends s.Settled a where
  ready : ∀ w ∈ m.c.sockets, (s.thread w).Ready (a.shot w)
  frames : FramesOK d.j a.G a.ref.z (a.shell.red 0)

variable {s a}

namespace Settled

variable (h : s.Settled a) {n w}
include h

lemma warm : Warm d a.x.refY := Player.ref h.player h.toWorks

lemma point_at (hw : w ∈ m.c.sockets) : (s.thread w).Point a.ref (a.x.offset w) :=
  h.point _ h.player.box _ hw

lemma guard (hn : n ∈ m.c.nodes) : (s.spring n).Guard d.j.P a.g a.G :=
  (h.player.plays ⟨n,hn⟩).guard (congrFun h.zero ⟨n,hn⟩)

lemma pinch (hn : n ∈ m.c.nodes) :
    ∃ v ∈ (top d).tests n, AtBridge d.j.P a.G ((s.snap a).bridge n) v :=
  let ⟨_, p, e⟩ := (h.player.plays ⟨n,hn⟩).pinch (congrFun h.zero ⟨n,hn⟩)
  ⟨_, fun _ => p, e⟩

lemma gate [HeaderFace] (b) (hb : b ∈ m.c.gates) : (s.snap a).gate b ∈ tube := by
  by_cases e : b.kind = .write
  · rw [Snap.gate, gateAt_write e]
    exact h.player.stable.red_mem _
  · rw [s.lamp a e]
    exact h.warm.gate b hb

end Settled

namespace Launched

variable (h : s.Launched a) {w}
include h

lemma tidy : (s.snap a).Tidy (top d) where
  job := h.base.job
  clean := h.player.stable.clean.of_le h.base.loss_top
  center n hn := (h.player.plays ⟨n,hn⟩).center (congrFun h.zero ⟨n,hn⟩)
  speed _ hn := h.warm.sound.speed hn
  point _ hw := by rw [Snap.point, stamp]; exact (h.ready _ hw).flight.finish
  ne _ hw := (h.ready _ hw).flight.lives.finish.2

lemma covered (hw : w ∈ m.c.sockets) :
    Covered w.side a.G ((s.snap a).time w) ((s.snap a).state w) := by
  rw [stamp]; exact (h.ready _ hw).covered

lemma frames' : FramesOK (top d) a.G (s.snap a).z (a.shell.red 0) :=
  ⟨h.frames.seed,h.frames.logic,h.frames.write⟩

variable [CellAPI]

lemma coherent : (s.snap a).Coherent (top d) := by
  intro n _ c _ side
  refine ⟨((s.spring n).offset d.j.P a.ref.g a.ref.g side (a.ref.cell n) -
    (s.spring n).offset d.j.P a.g a.G side c + d.j.P * a.ref.z (.offset n side)) / d.j.P, ?_⟩
  rintro w hw rfl rfl b rep
  rw [show (top d).P = d.j.P from rfl, mul_div_cancel₀ _ h.base.pos.ne']
  rw [Snap.Represents, stamp] at rep
  exact (h.ready _ hw).label rep

lemma valid [HeaderFace] (miss : s.miss a = 0)
    (clear : ∀ w ∈ m.c.sockets,
      Clear d.j.P a.G w.side ((s.snap a).bridge (w.bridge m.c))
        ((s.snap a).time w) ((s.snap a).state w)) :
    (s.snap a).Valid (top d) where
  toTidy := h.tidy
  red := ⟨_, h.player.stable.redFrame⟩
  ray_reg t _ := h.tidy.clean.cd _ (h.player.stable.red_mem t)
  frames := h.frames'
  joined := (s.snap a).join _ (fun w hw => congrFun miss ⟨w,hw⟩)
  coherent := h.coherent
  clear := clear
  covered _ := h.covered
  loaded _ hw := by rw [stamp]; exact (h.ready _ hw).loaded

end Launched

/-! ## Continuity through motions -/

section
variable [HeaderFace] [HeaderStrong]

namespace Motion

variable {f} (h : s.Motion l f a) (ha : s.Launched a)
include h ha

section
variable (ev : ∀ᶠ i in l, s.Launched (f i))
include ev

lemma thread {w} (hw : w ∈ m.c.sockets) :
    (s.thread w).Tracks l (fun i => (f i).shot w) (a.shot w) :=
  ⟨ha.ready _ hw, ev.mono fun _ hi => hi.point_at hw,
    h.bg, (Dial.c_offset w).continuousAt.tendsto.comp h.param,
    ev.mono fun _ hi => hi.guard (h.base.node hw),
    h.morph_raw.smooth.lite order_two, h.morph.smooth.lite order_two⟩

lemma spring {n} (hn : n ∈ m.c.nodes) :
    (s.spring n).Tracks d.j.P l (fun i => (f i).g) (fun i => (f i).G) a.g a.G :=
  (h.mounted n hn).works.tracks (ha.guard hn) (ev.mono fun _ hi => hi.guard hn)
    (h.morph_raw.smooth.lite order_two) (h.morph.smooth.lite order_two)

end

lemma writes [Frame.ReadingAPI] [Frame.ZoomAPI] {b} (hb : b ∈ m.c.writes) :
    TendsCAt (top d).depth l (fun i => (s.sample (f i)).v b)
      ((s.sample a).v b) ((s.snap a).gate b) := by
  obtain ⟨g, w⟩ := m.c.mem_writes.mp hb
  have le : (top d).depth + d.j.a + 5 ≤ m.order := by
    apply le_trans _ h.base.loss_top
    change _ ≤ (top d).depth + 4 * d.j.a + 150
    omega
  have t := Follows.tends_writePhase (j := d.j) (z := fun i _ => (f i).ref.z)
    (z₀ := fun _ => a.ref.z) h.morph.follow le w (ha.frames.write _ hb)
    (tendsCAt_const (h.bg.z _ (d.j.mem_keys.mpr (.inr g))))
    (tendsCAt_const (raw_col h.bg.z g))
  exact (tendsCAt_fixed.prodMk tendsCAt_id).andThen t

variable [FramesAPI]

lemma frames :
    TendsFrames d.j l (fun i => (f i).G) a.G (fun i => (f i).ref.z) a.ref.z
      (fun i => (f i).shell.red 0) (a.shell.red 0) :=
  frames_weak h.player.stable.present h.player.stable.red_mem ha.frames ha.gate h.morph.red
    (h.morph.smooth.lite order_two)
    (fun t => (h.morph.smooth.tends _ (h.player.stable.red_mem t)).of_le
      (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (order_two (m := m)))) h.bg.z

lemma chart {b} (hb : b ∈ m.c.gates) :
    Tendsto (fun i => s.chart (f i) b) l (𝓝 (s.chart a b)) := by
  have g := ha.gate b hb
  have t := physical_christ ((h.morph_raw.smooth.tends _ g).of_le
    (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (order_two (m := m))))
    (h.morph_raw.base.clean.reg _ g).sliced
  have j := ((h.recipe.choose_spec.chart a.ε b).continuousAt.tendsto.comp
    ((Dial.c_high.continuousAt.tendsto.comp h.param).prodMk_nhds
      ((t.tendsto_apply ((h.frames ha).gate hb)).prodMk_nhds ((h.frames ha).frame hb))))
  apply j.congr'
  filter_upwards [h.wavelength] with i hi
  rw [Stage.chart, hi]; rfl

lemma knobs : TendsKnobs d.j l (fun i => s.knobs (f i)) (s.knobs a) := by
  intro p hp
  cases p with
  | special => exact tendsto_const_nhds
  | chart b k r =>
    have hb := ((d.j.mem_keys.mp hp).resolve_left id).1
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (h.chart ha (m.c.mem_emitters.mp hb).1) k) r
  | quotient b r =>
    have t := ((h.recipe.choose_spec.quotient a.ε b).continuousAt.tendsto.comp
      (Dial.c_high.continuousAt.tendsto.comp h.param))
    apply (tendsto_pi_nhds.mp t r).congr'
    filter_upwards [h.wavelength] with i hi
    rw [Stage.knobs, hi]; rfl
  | _ => exact h.bg.z _ hp

end Motion

variable [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] [CellAPI] [MarkAPI] [ReadingAPI]

lemma Motion.snap {f} (h : s.Motion l f a) (ha : s.Launched a)
    (ev : ∀ᶠ i in l, s.Launched (f i)) :
    Snap.Tracks (top d) l (fun i => s.snap (f i)) (s.snap a) where
  base := ha.tidy
  ev := ev.mono fun _ hi => hi.tidy
  g := (h.morph.smooth.of_le h.base.loss_top).tends
  z := h.knobs ha
  source := h.morph.red
  bridge _ hn := (h.spring ha ev hn).bridge
  state _ hw := (h.thread ha ev hw).state
  anchor _ hw := (h.thread ha ev hw).anchor
  gate _ := (h.frames ha).gate
  scale _ := (h.frames ha).scale
  frame _ := (h.frames ha).frame
  v _ hb := h.writes ha hb
  bundle _ hw := by simp only [stamp]; exact (h.thread ha ev hw).bundle

lemma miss_moves : s.Moves (s.Launched ·) s.miss :=
  fun h ha e => tendsto_pi_nhds.mpr fun w => (h.snap ha e).miss w.property

lemma low_moves : s.Moves (s.Launched ·) s.low :=
  fun h ha e => tendsto_pi_nhds.mpr fun r => (h.snap ha e).low r.property

variable [Skill] [SkillAPI] [BridgeAPI]

lemma rate_moves : s.Moves (s.Launched ·) s.rate :=
  fun h ha e => tendsto_pi_nhds.mpr fun n => ((h.snap ha e).rate n.property).sub tendsto_const_nhds

def Scorable (s : Stage d) (a : Take d) : Prop :=
  s.Launched a ∧ (s.snap a).Valid (top d)

omit [Skill] [SkillAPI] [BridgeAPI] in
lemma program_moves : s.Moves s.Scorable s.program :=
  fun h ha e => (h.snap ha.1 (e.mono fun _ hi => hi.1)).program

lemma high_moves [TransferAPI] [TailAPI] [EndAPI] : s.Moves s.Scorable s.high := by
  intro _ _ _ _ h ha e
  refine tendsto_pi_nhds.mpr fun r => ?_
  exact Tendsto.mul (tendsto_const_nhds.congr'
    (h.wavelength.mono fun _ hi => congrArg (fun z => High.weight z r) hi.symm))
    ((h.snap ha.1 (e.mono fun _ hi => hi.1)).eval ha.2
      (e.mono fun _ hi => hi.2.joined) (High.mem_highs.mp r.property).1)

end

/-! ## Asymptotics through scenes -/

variable {f : Hy (Take d)} {x : Dial m}

namespace Scene

variable (h : s.Scene f x)
include h

lemma ref_eq : x.refY = x.y := by rw [Dial.refY, Dial.y, h.pin, h.det]

lemma box : x ∈ s.box :=
  h.near.closed Metric.isClosed_closedBall (h.player.mono fun p => p.box)

lemma inK : x ∈ s.K := h.sub h.box

lemma warm : Warm d x.refY := h.ref _ h.inK

lemma settled (z : Ev (s.test f = 0)) : Ev (s.Settled f) :=
  (h.player.and z).mono fun p => ⟨h.toWorks, p.1, p.2⟩

lemma point_at {w} (hw : w ∈ m.c.sockets) :
    (s.thread w).Point (refBG d x) (x.offset w) :=
  h.point _ h.box w hw

lemma positive : Ev (0 < f.ε) := h.screen.reply.pos
lemma small : Near (𝓝 0) f.ε := h.screen.reply.small

lemma ref_g : (refBG d x).g = (Weak.raw d x).i := congrArg (fun y => (d.bg y).i) h.ref_eq

lemma waves : Waves m.order tube (s.b.hot x) f.ε (refBG d x).g f.g f.G := by
  rw [h.ref_g]; exact h.screen.reply.toWaves

lemma limit : ∃ c ci, HeaderLimit m.φ 0.197 f.shell c ci (d.bg x.refY) :=
  h.ref_eq.symm ▸ h.screen.limit

lemma source : Near (𝓝 (refBG d x).source) (s.snap f).source := by
  obtain ⟨_, _, hl⟩ := h.limit
  rw [h.warm.source]
  exact (hl.red 0 trivial).tendsto_apply tendsto_const_nhds

variable [HeaderFace]

lemma stable : Stable d (d.bg x.refY) := h.base.stable h.warm.disk

lemma present : Frame.Present d.j.a d.j.P (refBG d x).g (refBG d x).source := by
  rw [h.warm.source]; exact h.stable.present

lemma red_mem (t) : Frame.point (refBG d x).g (refBG d x).source t ∈ tube := by
  rw [h.warm.source]; exact h.stable.red_mem _

lemma off (t) : rad (sp (Frame.point (refBG d x).g (refBG d x).source t)) ∈
    Ioo m.φ.rho 0.14 := by
  rw [h.warm.source, show (refBG d x).g = (d.bg x.refY).i from rfl, h.stable.red_point, sp_tx]
  obtain ⟨lo, hi⟩ := h.stable.red_rad t
  exact ⟨h.base.valid.farm.rho_lt.trans ((by norm_num : (1e-3 : ℝ) < _).trans lo),
    hi.trans (by norm_num)⟩

variable [HeaderStrong]

lemma bg : BG.Tracks tube uf (fun _ => f.ref) (refBG d x) :=
  h.base.track h.warm
    (tendsto_nhdsWithin_iff.mpr ⟨Dial.c_refY.continuousAt.tendsto.comp h.near.tendsto,
      h.player.mono fun p => (p.ref h.toWorks).disk⟩)

lemma morph : Morph d uf (fun _ => f.raw) (d.bg x.refY) :=
  h.base.morph h.warm.disk
    (tendsto_nhdsWithin_iff.mpr ⟨h.ref_eq.symm ▸ Dial.c_y.continuousAt.tendsto.comp h.near.tendsto,
      h.player.mono fun p => (p.raw h.toWorks).disk⟩)

variable [FramesAPI]

lemma frames :
    TendsFrames d.j uf (fun _ => f.G) (refBG d x).g
      (fun _ => f.ref.z) (refBG d x).z (fun _ => f.shell.red 0) (refBG d x).source :=
  let off : TendsCOn 1 uf (fun _ => f.G) (refBG d x).g {z | rad (sp z) ∈ Ioo m.φ.rho 0.14} :=
    by rw [h.ref_g]; exact h.screen.off
  frames_weak h.present h.red_mem h.warm.sound.accepts.valid.frames h.warm.gate h.source
    h.waves.lite (fun t => off _ (h.off t)) h.bg.z

lemma gate {b} (hb : b ∈ m.c.gates) :
    Near (𝓝 ((refBG d x).sample.gate b)) ((s.snap f).gate b) :=
  h.frames.gate hb

lemma scale {b} (hb : b ∈ m.c.gates) :
    Near (𝓝 ((refBG d x).sample.scale b)) ((s.snap f).scale b) :=
  h.frames.scale hb

lemma frame {b} (hb : b ∈ m.c.gates) :
    Near (𝓝 ((refBG d x).sample.frame b)) ((s.snap f).frame b) :=
  h.frames.frame hb

lemma near_site [MarkAPI] [ReadingAPI] {c} (hc : c ∈ m.c.cords) :
    Near (𝓝 ((refBG d x).sample.event c)) ((s.snap f).site c) := by
  cases c with
  | arm => exact h.gate (m.c.mem_arms.mp (m.c.arm_mem_cords.mp hc)).1
  | link => exact h.bg.event hc

end Scene

structure Opening (s : Stage d) (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Scene f x where
  test : Ev (s.test f = 0)

abbrev shot (d : Desk m) (x : Dial m) (w) :=
  Thread.reference (refBG d x) (x.offset w)

namespace Opening

variable (h : s.Opening f x)
include h

lemma settle : Ev (s.Settled f) := h.settled h.test

lemma guard {n} (hn : n ∈ m.c.nodes) : Ev ((s.spring n).Guard d.j.P f.g f.G) :=
  h.settle.mono fun a => a.guard hn

lemma spring {n} (hn : n ∈ m.c.nodes) :
    (s.spring n).Tracks d.j.P uf (fun _ => f.g) (fun _ => f.G) (refBG d x).g (refBG d x).g :=
  (h.mounted _ hn).works.tracks (h.quiet _ h.box _ hn).guard (h.guard hn) h.waves.bg_lite h.waves.lite

lemma bridge {n} (hn : n ∈ m.c.nodes) :
    Near (𝓝 ((refBG d x).bridge n)) ((s.snap f).bridge n) := by
  rw [← (h.quiet _ h.box _ hn).bridge]
  exact (h.spring hn).bridge

variable [HeaderFace] [HeaderStrong] [CellAPI] {w : Socket}

lemma thread (hw : w ∈ m.c.sockets) :
    (s.thread w).Tracks uf (fun _ => f.shot w) (shot d x w) :=
  ⟨(h.point_at hw).ready, h.settle.mono (fun p => p.point_at hw), h.bg,
    h.near.map_nhds (Dial.c_offset w).continuousAt, h.guard (h.base.node hw),
    h.waves.bg_lite, h.waves.lite⟩

variable [MarkAPI] [ReadingAPI]

lemma time (hw : w ∈ m.c.sockets) :
    Near (𝓝 ((refBG d x).time w)) ((s.snap f).time w) := by
  simp only [stamp]; exact (h.thread hw).stamp

lemma state (hw : w ∈ m.c.sockets) :
    Near (𝓝 ((refBG d x).state w (x.offset w))) ((s.snap f).state w) := by
  have e : (s.thread w).state (shot d x w) = _ := (h.point_at hw).state_ref
  exact e ▸ (h.thread hw).state

lemma anchor (hw : w ∈ m.c.sockets) :
    Near (𝓝 ((refBG d x).anchor w (x.offset w))) ((s.snap f).anchor w) := by
  exact Thread.anchor_ref (s.thread w) (refBG d x) (x.offset w) ▸ (h.thread hw).anchor

lemma covector (hw : w ∈ m.c.sockets) :
    Near (𝓝 ((refBG d x).gradAt w (x.offset w))) ((s.snap f).covector w) := by
  have pt := h.point_at hw
  rw [h.warm.sound.covector hw pt.opens]
  have hz := pt.flight.start
  exact Snap.tendsto_wav
    ((h.waves.lite.metric _ hz).tendsto_apply
      (tendsto_tx₄ (h.time hw) (h.state hw).tendsto.fst_nhds))
    (h.state hw).tendsto.snd_nhds
    (h.waves.lite.regular _ hz).sliced pt.flight.lives.start.2

variable [FramesAPI]

lemma launch : Ev (s.Launched f) := by
  have r : Ev (∀ w ∈ m.c.sockets, (s.thread w).Ready (f.shot w)) :=
    (eventually_all_finset _).mpr fun _ hw => (h.thread hw).ev
  filter_upwards [h.settle, r, h.frames.ok] with i a b c using ⟨a,b,c⟩

lemma miss : Near (𝓝 x.miss) (s.miss f) := by
  refine near_pi.mpr ?_
  rintro ⟨w,hw⟩
  have y := (h.state hw).tendsto.fst_nhds.sub ((spCLM 3).continuous.continuousAt.tendsto.comp
    (h.near_site (m.c.mem_sockets.mp hw)).tendsto)
  have e : ((refBG d x).state w (x.offset w)).1 -
      (spCLM 3) ((refBG d x).sample.event w.cord) = x.miss ⟨w,hw⟩ := by
    change sp (_ + tx _ _) - sp ((refBG d x).sample.event w.cord) = _
    rw [sp_add, sp_tx, add_sub_cancel_left, x.offset_eq hw]
  rw [e] at y
  exact y

end Opening

structure Hit (s : Stage d) (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Opening f x where
  hit : Ev (s.miss f = 0)
  centered : x.miss = 0

namespace Hit

variable (h : s.Hit f x)
include h

lemma offset (w) : x.offset w = 0 := by
  rw [Dial.offset, h.centered]; exact Dial.offset_zero (m := m) _

lemma joined : Ev ((s.snap f).Joined (top d)) :=
  h.hit.mono fun e => Snap.join _ _ (fun w hw => congrFun e ⟨w,hw⟩)

variable [HeaderFace] [HeaderStrong] [CellAPI] [MarkAPI] [ReadingAPI] {w : Socket}

lemma value (hw : w ∈ m.c.sockets) :
    Near (𝓝 ((refBG d x).sample.U w ((refBG d x).sample.event w.cord)))
      ((s.snap f).anchor w) := by
  have y := h.anchor hw; rwa [BG.anchor, h.offset, BG.point_zero] at y

lemma grad (hw : w ∈ m.c.sockets) :
    Near (𝓝 (SmoothBranching.grad ((refBG d x).sample.U w) ((refBG d x).sample.event w.cord)))
      ((s.snap f).covector w) := by
  have y := h.covector hw; rwa [BG.gradAt, h.offset, BG.point_zero] at y

lemma low [FramesAPI] : Near (𝓝 x.low) (s.low f) := by
  refine near_pi.mpr fun r => ?_
  have e : (refBG d x).sample.eval d.j.d 0 r = x.low r := h.base.rows _ h.warm.disk r
  rw [← e]
  exact Rough.tendsto_eval (l := uf) (s := (refBG d x).sample)
    (f := fun i => (s.snap (@f i)).rough) (j := d.j)
    h.base.job h.warm.sound.regular (fun _ => h.value) (fun _ => h.grad)
    (fun _ => h.frame) r.property

end Hit

structure Matched (s : Stage d) (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Hit f x where
  match_low : Ev (s.low f = 0)
  low_zero : x.low = 0

namespace Matched

variable (h : s.Matched f x)
include h

lemma back : x.refY = 0 := by rw [Dial.refY, h.low_zero]; rfl

lemma zero : x.y = 0 := h.ref_eq ▸ h.back

lemma origin_eq : refBG d x = (origin d).u := by
  rw [refBG, h.back, h.base.bg_zero]

lemma shell : d.bg x.refY = d.s.shell := by rw [h.back, h.base.zero]

lemma tuned {n} (hn : n ∈ m.c.nodes) :
    (s.spring n).Sharp d.j.d.J d.j.P f.ε (x.frequency n) f.g f.G d.s.i :=
  h.sharp h.zero h.test n hn

lemma rate : Near (𝓝 x.rate) (s.rate f) := by
  refine near_pi.mpr ?_
  rintro ⟨n,hn⟩
  have y := ((h.tuned hn).exponent.tendsto.div_const d.j.P).sub
    (tendsto_const_nhds (x := m.π.design.rate n))
  rw [mul_div_cancel_right₀ _ h.base.pos.ne', x.frequency_eq hn, add_sub_cancel_left] at y
  exact y

end Matched

structure Tuned (s : Stage d) (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Matched f x where
  match_rate : Ev (s.rate f = 0)
  rate_zero : x.rate = 0

section
variable [HeaderFace] [HeaderStrong] [CellAPI] [MarkAPI] [ReadingAPI] [FramesAPI]
  [Frame.ReadingAPI] [Frame.ZoomAPI] {t : Hy (Tape m)} (h : s.Campaign t)
include h

lemma Campaign.hit : s.Reach (fun x => x.2.2.2) s.Hit :=
  h.opening.step miss_moves (fun a z => Opening.launch ⟨a, z⟩) (fun a z => Opening.miss ⟨a, z⟩)
    (fun a z e r => ⟨⟨a, z⟩, e, r⟩)

lemma Campaign.matched : s.Reach (fun x => x.2.2.2.2) s.Matched :=
  h.hit.step low_moves (fun _ g => g.launch) (fun _ g => g.low) (fun _ g e r => ⟨g, e, r⟩)

lemma Campaign.tuned [Skill] [SkillAPI] [BridgeAPI] :
    s.Reach (fun x => x.2.2.2.2.2) s.Tuned :=
  h.matched.step rate_moves (fun _ g => g.launch) (fun _ g => g.rate) (fun _ g e r => ⟨g, e, r⟩)

end

/-! ## Pair-position tests -/

section
variable (s a)

def probe (c : Cord) :=
  (s.thread (target c)).probe (a.shot (target c)) (s.b.L.pair c)

def shear : Shear m :=
  fun c i => s.probe a c i - sp (((s.b.L.pair c).v i).x) + a.x.shear c i

def Split : Prop :=
  s.Launched a ∧ ∀ c ∈ m.c.cords,
    (s.thread (target c)).Split (a.shot (target c)) (s.b.L.pair c)

end

section
variable [HeaderFace] [HeaderStrong] [CellAPI] [MarkAPI] [ReadingAPI]

lemma shear_moves : s.Moves (s.Split ·) s.shear := by
  intro _ _ _ _ h ha e
  refine tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mpr fun i => ?_
  have t := (h.thread ha.1 (e.mono fun _ hi => hi.1)
    (target_mem c.property)).probe (ha.2 _ c.property) i
  have y := Dial.c_shear.continuousAt.tendsto.comp h.param
  exact (t.sub tendsto_const_nhds).add (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp y c) i)

namespace Matched

variable (h : s.Matched f x)
include h

omit [MarkAPI] [ReadingAPI] in
lemma tracks {w} (hw : w ∈ m.c.sockets) :
    (s.thread w).Tracks uf (fun _ => f.shot w) (Thread.reference (origin d).u 0) := by
  have t := h.thread hw; rwa [shot, h.origin_eq, h.offset] at t

lemma split [FramesAPI] : Ev (s.Split f) :=
  h.launch.and ((eventually_all_finset _).mpr fun _ hc =>
    (h.tracks (target_mem hc)).split (h.warp.placed hc).split_ref)

lemma shear : Near (𝓝 x.shear) (s.shear f) := by
  refine near_pi.mpr fun c => near_pi.mpr fun i => ?_
  have p := h.warp.placed c.property
  have t := (h.tracks (target_mem c.property)).probe p.split_ref i
  rw [p.probe_ref] at t
  have b := t.sub (tendsto_const_nhds (x := sp (((s.b.L.pair c).v i).x)))
  have y := h.near.map_nhds Dial.c_shear.continuousAt
  have r := b.add (near_pi.mp (near_pi.mp y c) i)
  rw [sub_self, zero_add] at r
  exact r

end Matched

structure Aimed (s : Stage d) (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Tuned f x where
  aim : Ev (s.shear f = 0)
  shear_zero : x.shear = 0

theorem Campaign.aim [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]
    [Skill] [SkillAPI] [BridgeAPI] {t : Hy (Tape m)} (h : s.Campaign t) :
    s.Reach Dial.high s.Aimed :=
  h.tuned.step shear_moves (fun _ g => g.split) (fun _ g => g.shear) (fun _ g e r => ⟨g, e, r⟩)

end

/-! ## Visibility and socket boosts -/

omit [SiteCore] in
lemma phase (s : Stage d) (a : Take d) (w) :
    (s.sample a).U w = (s.thread w).phase (a.shot w) := by
  change dialed _ _ _ _ ((s.snap a).time w) _ _ _ = _
  rw [stamp]; rfl

omit [SiteCore] in
lemma dU (hj : (s.snap a).Joined (top d)) {w} (hw : w ∈ m.c.sockets) :
    High.dU (s.sample a) w =
      High.load ((s.thread w).phase (a.shot w)) ((s.thread w).event (a.shot w)) := by
  have e : (s.sample a).event w.cord = (s.snap a).point w := hj.event hw
  rw [High.dU, e, Snap.point, stamp, phase]
  rfl

namespace Aimed

variable (h : s.Aimed f x)
include h

lemma probe {c} (hc : c ∈ m.c.cords) (i) :
    Ev (s.probe f c i = sp (s.b.v f.x (.pair c i)).x) :=
  h.aim.mono fun e => by
    rw [Bank.pair_sp, Dial.shift_eq _ hc]
    rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
    exact congrFun (congrFun e ⟨c,hc⟩) i

lemma heat : s.b.hot x = s.b.L.heat :=
  h.hot h.base h.zero h.shear_zero

lemma wave : Waves m.order tube s.b.L.heat f.ε (origin d).u.g f.g f.G := by
  rw [← h.origin_eq, ← h.heat]
  exact h.waves

lemma order : d.j.d.J ≤ m.order :=
  le_trans (Nat.le_add_right ..) h.base.J_le

variable [MarkAPI] [DAGAPI]

lemma vertex {p} (hp : p ∈ Place.all m) :
    s.b.v x p = s.b.L.v p :=
  h.v_eq h.base h.zero h.shear_zero hp

lemma kick {c} (hc : c ∈ m.c.cords) (i) :
    Kick d.j.d.J tube s.b.L.heat f.ε (origin d).u.g f.g f.G
      ((s.b.L.pair c).v i) (s.b.v f.x (.pair c i)) (s.b.pair c i x.high).phi := by
  have hp : .pair c i ∈ Place.all m := Place.pair_mem.mpr hc
  have k := h.screen.kick hp rfl
  rw [h.heat, h.vertex hp, ← h.ref_g, h.origin_eq] at k
  exact k.weaken h.order

variable [HeaderFace] [HeaderStrong] [CellAPI] {w : Socket}

omit [MarkAPI] [DAGAPI] in
lemma fast (hw : w ∈ m.c.sockets) :
    (s.thread w).Fast d.j.d.J s.b.L.heat f.ε (origin d).u (f.shot w) :=
  ⟨h.base.J, h.warp.point w hw, h.wave.weaken h.order, h.tracks hw,
    (h.tuned (h.base.node hw)).boost⟩

variable [ReadingAPI]

lemma graph (hw : w ∈ m.c.sockets) :
    GraphBoost (d.j.d.J - 1) f.ε ((s.thread w).graph (origin d).u (f.shot w))
      (grad (s.b.L.Q w x.high)) :=
  h.warp.graph (f := fun w => f.shot w)
    (fun _ => h.fast) (h.law x h.inK) (fun _ => h.kick)
    (fun _ _ _ => Ev.of_forall (Bank.pair_time ..)) (fun _ => h.probe) hw

variable [TailAPI]

lemma boost (hw : w ∈ m.c.sockets) :
    Boost (d.j.d.J - 1) f.ε (High.dU (s.sample f) w) 0 (grad (s.b.L.Q w x.high)) :=
  ((h.fast hw).load (h.graph hw)).congr
    (h.joined.mono fun hj => by rw [dU hj hw])

lemma visible :
    Ev (∀ w ∈ m.c.sockets,
      Clear d.j.P f.G w.side ((s.snap f).bridge (w.bridge m.c))
        ((s.snap f).time w) ((s.snap f).state w)) := by
  refine (eventually_all_finset _).mpr fun _ hw => ?_
  simp only [stamp]
  exact (h.fast hw).clear (h.graph hw)

variable [FramesAPI]

theorem scorable : Ev (s.Scorable f) := by
  filter_upwards [h.launch, h.hit, h.visible] with i a b v using ⟨a, a.valid b v⟩

lemma valid_snap : Ev ((s.snap f).Valid (top d)) := h.scorable.mono (·.2)

end Aimed

end Stage

/-! ## Boosts at writes

Here the ray doesn't pass through any sites; it is the *reading*
that requires work. We use the dedicated boost theorem for it.
-/

open scoped _root_.Matrix

structure Sheet (d : Desk m) where
  s : Shell
  z : Knob → ℝ

namespace Sheet

variable (p : Sheet d)

abbrev g := p.s.i
abbrev e := p.s.red 0

def gate := gateAt p.g p.z p.e
def frame := gateFrame p.g p.z p.e

def write (b : Gate) : Frame.Write :=
  ⟨d.j.P, p.g, p.e, p.s.rates d.j.a, p.z (.gateTime b), writePhase d.j p.g p.z p.e b⟩

lemma at_x {b} (hb : b ∈ m.c.writes) :
    p.gate b = tx (p.write b).t (p.write b).x :=
  gateAt_write (m.c.mem_writes.mp hb).2 ..

variable [SiteCore]

structure OK : Prop where
  base : Base d
  stable : Stable d p.s
  gate_mem : ∀ b ∈ m.c.gates, p.gate b ∈ tube
  frames : FramesOK d.j p.g p.z p.e

namespace OK

variable [HeaderFace] {p} (h : p.OK)
include h

lemma reg : Frame.RayReg d.j.P p.g p.e (d.j.d.J - 1 + d.j.a + 5 : ℕ) := by
  have le : d.j.d.J - 1 + d.j.a + 5 ≤ m.order := by
    apply le_trans _ h.base.loss_top
    change _ ≤ d.j.d.J + 4 * d.j.a + 150; omega
  exact fun t _ => (h.stable.clean.of_le le).cd _ (h.stable.red_mem t)

lemma reg' : Frame.RayReg d.j.P p.g p.e (d.j.a + 5 : ℕ) :=
  h.reg.mono (Nat.cast_le.mpr (by omega))

lemma facts [FramesAPI] : FramesFacts d.j p.g p.z p.e := by
  refine FramesAPI.facts h.stable.present ?_ h.frames
  intro a ha
  obtain ⟨ga, em⟩ := m.c.mem_emitters.mp ha
  rw [← gateAt_emit em p.g _ p.e]
  exact (h.stable.clean.reg _ (h.gate_mem a ga)).sliced

variable {b : Gate} (hb : b ∈ m.c.writes)
include hb

lemma det [FramesAPI] : (p.frame b)ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact (h.facts.tetrad (m.c.mem_writes.mp hb).1).orient.ne'

lemma pen [FramesAPI] :
    (p.write b).p (p.write b).x = sp ((p.frame b)ᵀ⁻¹ *ᵥ Hb.red) := by
  rw [Frame.Write.p, ← p.at_x hb]
  have y : (p.frame b)ᵀ *ᵥ grad (p.write b).v (p.gate b) = Hb.red :=
    h.facts.write_grad h.reg' hb
  rw [← y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.det hb)),
    Matrix.one_mulVec]

variable [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma phase : WritePhaseFacts d.j p.g p.z p.e b :=
  writePhase_facts h.stable.present h.reg' (m.c.mem_writes.mp hb).2 (h.frames.write _ hb)

lemma valid : (p.write b).Valid d.j.a (d.j.d.J - 1) := by
  refine ⟨h.stable.redFrame, h.reg, _, inv_pos.mpr (h.phase hb).den_pos, .of_forall fun _ => ?_⟩
  change writePhase _ _ _ _ _ _ = _ * Frame.optical _ (p.s.rates d.j.a) _ _
  rw [writePhase_eq, div_eq_inv_mul, Shell.rates, h.stable.P]; rfl

lemma through {U} (mem : ∀ t, Frame.point p.g p.e t ∈ U) (t) :
    Through p.g U (p.write b).t (p.write b).center t := by
  have tr (a) : Through p.g U 0 p.e a :=
    ⟨h.stable.present.facts.lives _, fun _ _ => mem _⟩
  have f : RedOpticalFacts d.j p.g p.e := redOptical_facts h.stable.present h.reg'
  have pos := mul_pos (inv_pos.mpr (h.phase hb).den_pos) f.pos
  apply (show (p.write b).center = rescale _ _ from ?_) ▸
    (through_rescale pos).mpr ((tr (p.write b).t).changeStart (tr t))
  rw [Frame.Write.center, Frame.Write.p]
  change (_, sp (grad (writePhase _ _ _ _ _) (Frame.point p.g p.e _))) = _
  rw [writePhase_grad, f.grad, smul_smul, sp_smul, cov, sp_wav]
  rfl

end OK

theorem boost [FramesAPI] [Frame.BoostAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] [HeaderFace]
    {p} (h : OK (d := d) p) {q : Hy (Sheet d)} (ev : Ev q.OK)
    {b} (hb : b ∈ m.c.writes)
    (gate : Near (𝓝 (p.gate b)) (q.gate b))
    (frame : Near (𝓝 (p.frame b)) (q.frame b))
    (speed : Near (𝓝 (p.s.rates d.j.a).speed) (q.s.rates d.j.a).speed)
    {hot} {ε : Hy ℝ} {g}
    (mem : ∀ t, Frame.point p.g p.e t ∈ tube \ hot)
    (wave : Waves m.order tube hot ε p.g g q.g) :
    TendsJet (d.j.d.J - 1) uf
      (fun _ y => High.load (writePhase d.j q.g q.z q.e b) (q.gate b) (ε • y)) (fun _ => 0)
      (fun _ => sp ((p.frame b)ᵀ⁻¹ *ᵥ Hb.red)) 0 := by
  have pen : Near (𝓝 ((p.write b).p (p.write b).x)) ((q.write b).p (q.write b).x) := by
    rw [h.pen hb]
    exact ((spCLM 3).continuous.continuousAt.tendsto.comp
      ((frame.tendsto.matrix_transpose.matrix_inv (h.det hb)).matrix_mulVec tendsto_const_nhds)).congr'
        (ev.mono fun hi => (hi.pen hb).symm)
  simp only [at_x _ hb] at gate
  have time : Near (𝓝 (p.write b).t) (q.write b).t := near_pi.mp gate 0
  have pos : Near (𝓝 (p.write b).x) (q.write b).x :=
    near_pi.mpr fun i => near_pi.mp gate i.succ
  have center : Near (𝓝 (p.write b).center) (q.write b).center := pos.prodMk pen
  have le : d.j.d.J - 1 ≤ m.order := by have := h.base.J_le; omega
  have r := wave.away_boost time center (time.add (.const d.j.P)) (h.through hb mem _)
  have plot : Frame.WritePlot d.j.a (d.j.d.J - 1) uf (fun _ => q.write b) @ε (p.write b) :=
    ⟨h.valid hb, ev.mono fun hi => hi.valid hb, wave.ne, tendsto_const_nhds,
      speed, (r.of_le le).jet⟩
  refine (plot.tends_p (by have := h.base.J; omega) wave.small pen).congr ?_
    (.of_forall fun _ => h.pen hb)
  refine .of_forall fun i => .of_forall fun y => ?_
  dsimp only
  rw [High.load, at_x _ hb, ← tx_add, add_zero]
  rfl

end Sheet

namespace Stage

def sheet (s : Stage d) (a : Take d) : Sheet d :=
  ⟨a.shell, (s.snap a).z⟩

def reference (d : Desk m) (x : Dial m) : Sheet d :=
  ⟨d.bg x.refY, (refBG d x).z⟩

variable [SiteCore] {s : Stage d} {a : Take d} {f : Hy (Take d)} {x : Dial m}

section
variable [HeaderFace]

lemma Launched.sheet_ok (h : s.Launched a) : (s.sheet a).OK :=
  ⟨h.base, h.player.stable, h.gate, h.frames.seed, h.frames.logic, h.frames.write⟩

namespace Scene

variable (h : s.Scene f x)
include h

omit [HeaderFace] in
lemma gate_eq : (reference d x).gate = (refBG d x).sample.gate :=
  congrArg (gateAt _ _) h.warm.source.symm

omit [HeaderFace] in
lemma frame_eq : (reference d x).frame = (refBG d x).sample.frame :=
  congrArg (gateFrame _ _) h.warm.source.symm

lemma reference_ok : (reference d x).OK := by
  refine ⟨h.base, h.stable, by rw [h.gate_eq]; exact h.warm.gate, ?_⟩
  have hh : FramesOK d.j _ _ (refBG d x).source := h.warm.sound.accepts.valid.frames
  rw [h.warm.source] at hh; exact hh

lemma speed : Near (𝓝 ((d.bg x.refY).rates m.θ.a).speed) (f.shell.rates m.θ.a).speed := by
  obtain ⟨_, _, l⟩ := h.limit
  rw [Frame.Rates.speed, l.seed.rates_κ]
  exact (txCLE 2).continuous.continuousAt.tendsto.comp
    ((l.near_κ.congr (l.header.mono fun y => y.rates_κ.symm)).prodMk l.near_b).tendsto

end Scene

lemma Aimed.away [MarkAPI] (h : s.Aimed f x) (t) :
    Frame.point (reference d x).g (reference d x).e t ∈ tube \ s.b.hot x := by
  change Frame.point (refBG d x).g ((d.bg x.refY).red 0) t ∈ _
  rw [← h.warm.source, h.heat]
  refine ⟨h.red_mem _, ?_⟩
  rintro ⟨p,hp,hb,k,eq⟩
  have z := h.fits.zone hp
  rw [ite_eq_left hb] at z
  have far := (h.off t).1
  rw [eq, sp_add, sp_tx, add_zero] at far
  exact (h.base.wing.tube _ z).not_ge far.le

end

/-! ## High scores -/

variable [HeaderFace] [HeaderStrong]

lemma Scene.lat (h : s.Scene f x) (e) (he : e ∈ m.c.links)
    (i) (r : DKey 3) (lo : 1 ≤ r.card) (hi : r.card ≤ d.j.d.J) :
    Near (𝓝 ((refBG d x).sample.z (.x e i r))) ((s.sample f).z (.x e i r)) :=
  h.bg.z (.x e i r) (d.j.mem_keys.mpr (.inr ⟨he, lo, hi⟩))

variable [CellAPI] [MarkAPI] [ReadingAPI] [DAGAPI] [TailAPI] [FramesAPI]

namespace Aimed

variable (h : s.Aimed f x)
include h

lemma gradient (w) (hw : w ∈ m.c.sockets) :
    Near (𝓝 (grad ((refBG d x).sample.U w) ((refBG d x).sample.event w.cord)))
      (grad ((s.sample f).U w) ((s.sample f).event w.cord)) :=
  (h.grad hw).congr (h.valid_snap.mono fun v => (v.grad hw).symm)

lemma momentum (w) (hw : w ∈ m.c.sockets) :
    Near (𝓝 (High.dU (refBG d x).sample w 0)) (High.dU (s.sample f) w 0) := by
  simp only [High.dU, High.load, tx_zero_zero, add_zero]
  exact (spCLM 3).continuous.continuousAt.tendsto.comp (h.gradient w hw).tendsto

end Aimed

variable [Skill] [SkillAPI] [BridgeAPI] [TransferAPI] [EndAPI]

namespace Aimed

variable (h : s.Aimed f x)
include h

lemma regular_sample : Ev ((s.sample f).Regular (top d)) :=
  h.valid_snap.mono fun v => v.regular

lemma low_rows : Ev ((s.sample f).ZeroRows d.j 0) :=
  (h.valid_snap.and h.match_low).mono fun q r hr =>
    (q.1.low hr).symm.trans (congrFun q.2 ⟨r,hr⟩)

lemma margins : Ev ((s.sample f).Margins (top d)) := by
  have mrg := eventually_link h.base.job h.warm.sound.regular h.warm.sound.margins h.regular_sample
    h.gradient (fun e he i k => h.lat e he i {k} (by simp) (by
      rw [Multiset.card_singleton]; exact le_trans (by decide) h.base.J))
  filter_upwards [h.launch, mrg] with i l link
  have ord := l.warm.sound.margins.ordered
  exact ⟨l.tidy.speed, ⟨ord.gates,ord.ordered,ord.links,ord.unique,ord.apart⟩, link,
    fun _ b hb => ne_zero_of_eq_one (h.recipe.choose_spec.fold _ l.player.pos b hb _)⟩

lemma success (z : Ev (s.high f = 0)) :
    Ev ((s.snap f).Success (top d)) := by
  filter_upwards [h.scorable, h.low_rows, h.margins, h.match_rate, z] with i sc low mrg rt z
  have rates : ∀ n ∈ m.c.nodes, (s.sample f).rate n = d.j.d.rate n :=
    fun n hn => sub_eq_zero.mp (congrFun rt ⟨n,hn⟩)
  exact ⟨sc.2, mrg, High.zeroRows (j := d.j) sc.1.player.pos low rates z, fun _ => sc.1.pinch⟩

variable [Frame.ReadingAPI] [Frame.ZoomAPI] [Frame.BoostAPI]

lemma trial :
    s.b.recipe.Trial (refBG d x).sample s.b.L.Q f.ε f.x.high x.high f.g (s.sample f) where
  pos := h.positive
  small := h.small
  dial := h.near.map_nhds Dial.c_high.continuousAt
  fits := Ev.of_forall (s.fits _)
  regular := h.regular_sample
  rows := h.low_rows
  gate _ := h.gate
  frame _ := h.frame
  scale _ := h.scale
  lat := h.lat
  momentum := h.momentum
  boost _ hw := (h.boost hw).jet.congr (.of_forall fun _ => .of_forall fun _ => by
    simp only [inc, zero_add]) .rfl
  bg_regular b hb := (h.launch.and h.morph.ev).mono fun y => y.2.clean.reg _ (y.1.gate b hb)
  background b hb := (h.morph.smooth.of_le h.base.J_le).tends _ (h.warm.gate b hb)
  away _ hb := (h.waves.weaken h.order).away_metric (h.gate hb)
    (by rw [h.origin_eq, h.heat]; exact h.fits.gate_clear hb) _
  tiny b hb := by
    have p := Place.lamp_mem.mpr hb
    have t := h.screen.tiny p rfl
    rw [h.vertex p] at t
    rw [h.origin_eq]
    exact ⟨_, Ev.of_forall (s.lamp _ (m.c.mem_emitters.mp hb).2).symm, t.weaken h.order⟩
  red _ hb := h.launch.mono fun y => (y.sheet_ok.phase hb).optical
  red_boost b hb := by
    have g := (m.c.mem_writes.mp hb).1
    rw [← h.frame_eq]
    exact Sheet.boost h.reference_ok (h.launch.mono fun y => y.sheet_ok) hb
      (by rw [h.gate_eq]; exact h.gate g)
      (by rw [h.frame_eq]; exact h.frame g) h.speed h.away h.waves

theorem high : Near (𝓝 x.high) (s.high f) :=
  h.benefit (by rw [← h.origin_eq]; exact h.trial)

end Aimed

/-- At full score success all dial limits are zero. -/
structure Perfect (s : Stage d) (f : Hy (Take d)) : Prop extends s.Aimed f 0 where
  match_high : Ev (s.high f = 0)

lemma Perfect.success (h : s.Perfect f) : Ev ((s.snap f).Success (top d)) :=
  h.toAimed.success h.match_high

variable [Frame.ReadingAPI] [Frame.ZoomAPI] [Frame.BoostAPI]

theorem Campaign.finish {t : Hy (Tape m)} (h : s.Campaign t)
    (win : ∀ f : Hy (Take d), s.Perfect f → Ev (d.won f.x f.shell (s.program f))) : False := by
  refine h.aim.endgame high_moves program_moves (fun _ g => g.scorable) (fun _ g => g.high) ?_
  intro f x _ g z hi
  have e : x = 0 := Prod.ext g.pin (Prod.ext g.det (Prod.ext g.centered
    (Prod.ext g.low_zero (Prod.ext g.rate_zero (Prod.ext g.shear_zero hi)))))
  subst x
  exact win f ⟨g,z⟩

end Stage

/-! ## Victory: graph continuation -/

namespace Stage

namespace Perfect

open SmoothBranching.Geometry

variable [SiteCore] {s : Stage d} {f : Hy (Take d)} (h : s.Perfect f)
include h

lemma good : (origin d).Good := h.fits.good

lemma mount : (refBG d 0).Mounted Weak.tube d.s.program := by
  rw [h.origin_eq]; exact h.good.mount

lemma g : (refBG d 0).g = d.s.i := by rw [h.origin_eq]; rfl

omit h [SiteCore] in
lemma program_bridge (s : Stage d) (a : Take d) {n} (hn : n ∈ m.c.nodes) :
    (s.program a).bridge n = (s.snap a).bridge n :=
  (s.snap a).program_bridge hn

lemma program_bridge_near (n) (hn : n ∈ m.c.nodes) :
    Near (𝓝 (d.s.program.bridge n)) ((s.program f).bridge n) :=
  h.mount.bridge hn ▸ (h.bridge hn).congr (.of_forall (program_bridge s _ hn).symm)

lemma local_bridge (n) (hn : n ∈ m.c.nodes) :
    LocalBridge d.j.P Sector.R d.s.i (d.s.program.bridge n) f.G ((s.program f).bridge n) := by
  rw [← h.mount.bridge hn, ← (h.quiet 0 h.box _ hn).bridge, ← h.g]
  have t := h.spring hn
  exact (h.mounted _ hn).works.band.localBridge t.base.band
    (t.ev.mono fun _ z => z.band) t.band _ (.of_forall rfl)
    (.of_forall (program_bridge s _ hn).symm)

lemma lite : Lite uf (fun _ => f.G) d.s.i Weak.tube :=
  h.g ▸ h.waves.lite

lemma bridge_point [EndAPI] (n) (hn : n ∈ m.c.nodes) (t) :
    Near (𝓝 (d.s.program.bridgePoint d.s.i n t)) ((s.program f).bridgePoint f.G n t) := by
  have tr : Through d.s.i Weak.tube 0 (d.s.program.bridge n) t :=
    h.good.mount.bridge hn ▸ h.good.bridge_leg hn t
  exact tendsto_tx₄ tendsto_const_nhds (lite_pRay h.lite tr tendsto_const_nhds
    (h.program_bridge_near n hn) tendsto_const_nhds).fst_nhds

variable [HeaderFace] [HeaderStrong] [FramesAPI] [MarkAPI]

lemma logic_near (b) (hb : b ∈ m.c.emitters) :
    Near (𝓝 (logicEvent d.s.program.knob b)) (logicEvent (s.program f).knob b) := by
  obtain ⟨ga, em⟩ := m.c.mem_emitters.mp hb
  have t := h.gate ga
  rw [h.origin_eq, h.good.logic hb] at t
  apply t.congr
  refine Ev.of_forall ?_
  intro i
  rw [Snap.gate, gateAt_emit em]
  symm
  unfold logicEvent
  exact congr (congrArg tx ((s.snap f).knob (k := .gateTime b)
    ((top d).mem_keys.mpr (.inr ga))))
    (funext fun j => (s.snap f).knob (k := .gatePos b j) ((top d).mem_keys.mpr (.inr hb)))

variable [ReadingAPI]

lemma event_near (w) (hw : w ∈ m.c.cords) :
    Near (𝓝 (d.s.program.event w)) ((s.program f).event w) :=
  h.mount.event hw ▸ (h.near_site hw).congr (h.joined.mono fun j => (j.program_event hw).symm)

lemma program_time (w) (hw : w ∈ m.c.cords) :
    Near (𝓝 (d.s.program.time w)) ((s.program f).time w) :=
  near_pi.mp (h.event_near w hw) 0

lemma spare_ev [EndAPI] : Ev (Spare m.c f.G (s.program f) d.stage) := by
  have op := h.base.stage.isOpen
  have logic : Ev (∀ b ∈ m.c.emitters, logicEvent (s.program f).knob b ∈ d.stage) :=
    (eventually_all_finset _).mpr fun b hb =>
      h.logic_near b hb (op.mem_nhds (h.base.spare.logic b hb))
  have link : Ev (∀ e ∈ m.c.links, (s.program f).event (.link e) ∈ d.stage) :=
    (eventually_all_finset _).mpr fun e he =>
      h.event_near _ (m.c.link_mem_cords.mpr he) (op.mem_nhds (h.base.spare.link e he))
  have bridge : Ev (∀ n ∈ m.c.nodes, ∃ t, (s.program f).bridgePoint f.G n t ∈ d.stage) := by
    refine (eventually_all_finset _).mpr fun n hn => ?_
    obtain ⟨t, ht⟩ := h.base.spare.bridge n hn
    filter_upwards [(h.bridge_point n hn t).tendsto.eventually (op.eventually_mem ht)]
      with _ y using ⟨t,y⟩
  filter_upwards [logic, link, bridge] with _ b e n using ⟨b,e,n⟩

variable [CellAPI]

omit [FramesAPI] in
lemma program_ray (w) (hw : w ∈ m.c.cords) :
    Near (𝓝 (d.s.program.ray w)) ((s.program f).ray w) := by
  have sw : w.socket ∈ m.c.sockets := Snap.socket_mem (j := d.j) hw
  have nz : ((refBG d 0).state w.socket ((0 : Dial m).offset w.socket)).2 ≠ 0 :=
    (h.point_at sw).flight.lives.start.2
  have tn := (h.state sw).map_nhds (cd_normed (n := 0) nz).continuousAt
  rw [h.offset, h.mount.ray h.warm.sound.job sw, Cord.cord_socket] at tn
  exact tn.congr (.of_forall ((s.snap _).program_ray (j := top d) hw).symm)

variable [DAGAPI] [TailAPI] [Skill] [SkillAPI] [BridgeAPI] [TransferAPI] [EndAPI]

lemma marked_ev : Ev (IsMarked (top d) f.G (s.program f)) :=
  h.success.mono fun p => p.marked

variable [GraphPersistenceAPI]

lemma moves :
    MovesMarks m.c d.j.P d.s.program uf (fun _ => f.G) (fun _ => s.program f) where
  marks := h.marked_ev.mono fun y => y.rayMarks
  source := h.mount.source ▸ h.source
  bridge := h.program_bridge_near
  time := h.program_time
  ray := h.program_ray

lemma geo :
    GeoContinues m.c d.j.P Sector.R d.s.i d.s.shell.sheet d.s.program uf
      (fun _ => f.G) (fun _ => f.shell.sheet) (fun _ => f.shell.src)
      (fun _ => f.shell.sink) (fun _ => s.program f) := by
  have li : Lite uf (fun _ => f.G) (d.bg (Dial.y 0)).i {z | rad (sp z) < 0.14} := h.screen.lite
  rw [h.zero, h.base.zero] at li
  obtain ⟨_, _, hh⟩ := h.limit
  rw [h.shell] at hh
  have neighbor := hh.neighbor
    (fun _ hz => hz.2.trans_lt (by norm_num [Sector.R])) li
  exact h.good.geo.move h.base.marked.marks.boxed neighbor hh.poles h.moves h.local_bridge

lemma clear_crossing :
    Ev (ClearCrossing m.c d.j.P f.G f.shell.sheet (s.program f)) := by
  refine (eventually_all_finset _).mpr fun i hi => ?_
  by_cases em : i.gate.Emits
  swap
  · exact .of_forall fun _ he => (em he).elim
  let w := Socket.arm (Arm.into i)
  have hw : w ∈ m.c.sockets := Origin.Good.input_mem hi
  have ic : inCord i ∈ m.c.cords := m.c.mem_sockets.mp hw
  have tip : m.c.tip i ∈ m.c.nodes := h.base.node hw
  have clear :
      Ev (Clear d.j.P f.G .unstable ((s.snap f).bridge (m.c.tip i))
        ((s.program f).crossTime f.G f.shell.sheet i)
        (ray f.G ((s.snap f).time w) ((s.snap f).state w)
          ((s.program f).crossTime f.G f.shell.sheet i))) := by
    simp only [stamp]
    exact h.warp.cross hi em (h.fast hw) (h.graph hw) (h.geo.crossTime i hi)
  filter_upwards [clear] with r clear _
  obtain ⟨c, b, rep, vis⟩ := clear
  refine ⟨c, b, rep.about.toPinned, rep.about.center.trans
    (program_bridge s _ tip).symm, vis, rep.time, ?_⟩
  have ht : (s.program (@f r)).time (inCord i) = (s.snap (@f r)).time w :=
    (s.snap _).program_time ic
  have he : (s.program (@f r)).ray (inCord i) = normed ((s.snap (@f r)).state w) :=
    (s.snap _).program_ray ic
  rw [Program.along, ht, he, pRay_normed]
  exact rep.dir

theorem victory : Ev (d.won f.x f.shell (s.program f)) := by
  filter_upwards [h.marked_ev, h.geo.geo, h.clear_crossing, h.spare_ev, h.player]
    with i mk geo cross spare p
  refine ⟨⟨?_, p.stable.P.symm ▸ geo, fun _ => p.stable.P.symm ▸ cross⟩, spare⟩
  rw [p.stable.period]
  exact mk

end Perfect
end Stage

theorem makeWeakLaw [SiteCore] [HeaderFace] [HeaderStrong]
    [SectionAPI] [SlideAPI] [BH.API] [Band.API] [High.PairAPI] [High.RecipeAPI]
    [Frame.ReadingAPI] [Frame.ZoomAPI] [Frame.BoostAPI]
    [Skill] [SkillAPI] [BridgeAPI] [TransferAPI] [EndAPI]
    [CellAPI] [MarkAPI] [ReadingAPI] [DAGAPI] [TailAPI] [FramesAPI] [GraphPersistenceAPI] :
    WeakLaw where
  exclude _ _ vm hire :=
    let ⟨_, _, _, r⟩ := request vm hire
    let ⟨_, h⟩ := r.stage
    h.finish (fun _ g => g.victory)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Weak.makeWeakLaw

end Rig.Weak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
