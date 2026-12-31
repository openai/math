module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.BoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Sentinel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Green
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Reserving protected readings through the campaign

Ho2, Xo2. Two choices, one on each side of lane selection:

1. Choose the web (`Threats`) and discharge clearance at the base site.
   This **precedes** choosing the fleet; fleet selection can now take
   the web into account. The green web includes **all** red times.
2. After fleet selection, choose an optical command (`Booth`) with
   clearance for the bridge preparations and pin reading. **Only**
   the bridge footprints, and not the full mark footprint, are
   requested clear in fixed neighborhoods in I. Besides avoiding the
   closed collision set, this still secures reading out to red before
   needing the markings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section

open Set Cal Bichar Geometry
open Port.Control Port.Control.Base Ray
open scoped Topology

/-! ### Echo and radial helpers -/

lemma periodic_shift {β} {f : V 4 → β} {P : ℝ}
    (h : Function.Periodic f (tx P 0)) (x : V 4) (k : ℤ) :
    f (x + tx (k * P) 0) = f x := by
  convert h.zsmul k x using 2
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]

lemma echoSet_periodic {P} {U} :
    EchoSet P U ↔ Function.Periodic (· ∈ U) (tx P 0) := by
  constructor
  · intro h x
    simpa using propext (h.add_mem x 1)
  · intro h x hx k
    rwa [show _ = (x ∈ U) from periodic_shift h _ _]

lemma sp_bounded {U : Set (V 4)} {R} (h : ∀ x ∈ U, rad (sp x) ≤ R) :
    Bornology.IsBounded (sp '' U) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans (h x hx)

lemma port_web {e : Env} {s : Site} {W : Set (V 4)}
    (h : Cal.Web e.farm e.circuit s.shell s.program W) :
    Web s.P W :=
  ⟨h.closed, h.thin, sp_bounded h.tube, echoSet_periodic.mpr h.periodic⟩

lemma open_keyhole : IsOpen keyhole :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

/-! ### Data before fleet selection -/

variable [Base]
section
variable (e : Env)

/-- We use *tape* period in the optics constructions, transporting
site properties inside the proof. -/
abbrev P := (show0 e).P
abbrev baseSite := (show0 e).site
abbrev baseShell := (baseSite e).shell
abbrev sheet := (baseShell e).sheet
abbrev red := (baseShell e).red
abbrev job := e.job (P e)

def initial : Cast := ⟨(baseSite e).i, (baseSite e).program⟩

def width := (initial e).width (sheet e)
def jade := (initial e).green e.circuit (P e) (width e)

def sink (t : ℝ) := ((sheet e).phase t ((baseShell e).sink t)).1
def green := jade e ∪ (fun t => tx t (sink e t)) '' univ
def bridge := (initial e).bridges e.circuit
def port := Classical.epsilon (Cal.Web e.farm e.circuit (baseShell e) (baseSite e).program)
end

@[instance_reducible]
def makeThreats : Threats where
  threat e := ⟨green e, bridge e, port e⟩

structure BaseFacts [SiteCore] [SiteData] (e : Env) : Prop
    extends Story e false (show0 e) where
  good : SiteGood e false (baseSite e)
  marks : SiteMarks e (baseSite e)
  hem : Hem e false (show0 e)

attribute [local instance] makeThreats in
theorem makeSentinel [Requested] : Sentinel where
  sink _ t := .inr ⟨t, trivial, rfl⟩
  bridges {e} _ _ hn _ := .inl (Cast.sub (a := initial e) (Cast.bridge_mem hn))

namespace BaseFacts
open scoped Ultra.UPar

variable [SiteCore] [SiteData] {e : Env} (h : BaseFacts e)

lemma ofRendered [Stab.Stage] [StoryAPI] [SiteAssets]
    (hr : Rendered e false (show0 e)) : BaseFacts e where
  toStory := hr.bare.story
  good := hr.bare.good
  marks := hr.bare.good.marks
  hem := hr.bare.hem

include h

lemma header : Header e.farm 0.196 (baseShell e) := h.good.header

lemma period_eq : P e = (baseShell e).P := h.period
lemma pos : 0 < P e := h.period_eq.symm ▸ h.header.P_pos

lemma setup : (initial e).SetUp e.circuit (P e) Sector.R (sheet e)
    (baseShell e).src (baseShell e).sink := by
  rw [h.period_eq]
  exact ⟨h.marks.geo⟩

lemma initial_red [Hb.DAGAPI] : (initial e).red = red e :=
  funext fun _ => h.setup.red_phase

lemma web [PortAPI] :
    Cal.Web e.farm e.circuit (baseShell e) (baseSite e).program (port e) :=
  Classical.epsilon_spec (h.marks.hits.web h.header)

section
open SmoothBranching.Extensions
variable [HeaderFace]

lemma cd_sink : ContDiff ℝ 1 (sink e) := by
  let x := (baseShell e).sink 0
  let a := (sheet e).phase 0 x
  have hv := h.header.setting.valid
  have eq : sink e = fun t => (pRay (baseShell e).i 0 a t).1 := funext fun t => by
    dsimp only [a, x]
    rw [hv.invariant, h.header.ns.sinkPole.orbit.step]
    rfl
  rw [eq, contDiff_iff_contDiffAt]
  exact fun t => ((hv.lives 0 x t).p_cd1.comp t (contDiffAt_const.prodMk
    (contDiffAt_const.prodMk contDiffAt_id))).fst

lemma periodic_sink : Function.Periodic (sink e) (P e) := by
  rw [h.period_eq]
  intro t
  rw [sink, h.header.periodic_sink]
  exact congrArg (fun s : Sheet => (s.phase t _).1) h.header.setting.periodic.sheet

lemma ne_sink (t) : sink e t ≠ (red e t).1 := by
  intro he
  have ns := h.header.ns
  apply ns.ne t
  have ha := congrArg angle he.symm
  unfold red Shell.red sink sheet at ha
  rw [h.header.setting.valid.angle_phase,
    h.header.setting.valid.angle_phase, angle_eq (ns.sinkPole.orbit.rad t),
    angle_eq (ns.sourcePole.orbit.rad t)] at ha
  exact ha

variable [Hb.DAGAPI] [Hb.EndAPI]

lemma valid [PortAPI] :
    Threat.Valid (P e) (red e) (makeThreats.threat e) := by
  rw [← h.initial_red]
  have port : Web (P e) (port e) := h.period_eq.symm ▸ port_web h.web
  have hj := h.setup.valid_threat port
  have echo : EchoSet (P e) (green e) := by
    rintro x (hx | ⟨t, -, rfl⟩) k
    · exact .inl (hj.green.period hx k)
    · exact .inr ⟨t + k * P e, trivial, by dsimp only; rw [← tx_echo, h.periodic_sink.int_mul k t]⟩
  have co : ClearOn (initial e).red (green e) (initial e).pos (green e) := by
    intro a t x ht hx
    rcases Ultra.ev_or.mp hx with hx | hx
    · exact (h.setup.original.clear_green ht hx).mono subset_union_left
    · apply Clear.off ((ht.map_nhds h.cd_sink.continuous.continuousAt).congr ?_)
        (.inr ⟨_, trivial, rfl⟩) (h.initial_red.symm ▸ h.ne_sink a)
      refine hx.mono ?_
      rintro i ⟨u, -, he⟩
      obtain rfl : u = t := by simpa using congrFun he 0
      simpa using congrArg sp he
  exact ⟨co.web h.pos echo (Thin.union hj.green.thin
    (Thin.curve convex_univ (contDiff_id.tx h.cd_sink).contDiffOn)),
    hj.bridge, port, hj.sub.trans subset_union_left, fun t => .inl (hj.contains t), hj.off,
    co.trans h.setup.original.continuous_red h.pos echo h.setup.guide.red_period⟩

end

lemma gap_bridge {x} (hx : x ∈ bridge e) :
    (sheet e).gap x < 0 := h.setup.gap_bridges hx

lemma gap_green [Hb.DAGAPI] {x} (hx : x ∈ green e) :
    (sheet e).gap x ≤ 0 := by
  rcases hx with hx | ⟨t, -, rfl⟩
  · exact h.setup.gap_green hx
  · exact (h.setup.dag.setting.valid.gap_pt _ _).le

lemma gap_echo : Function.Periodic (sheet e).gap (tx (P e) 0) := by
  intro x
  rw [← tx_sp x, ← tx_echo]
  exact h.setup.gap_period _ _

lemma period_red [Hb.DAGAPI] [Hb.EndAPI] :
    Function.Periodic (red e) (P e) := h.initial_red ▸ h.setup.guide.red_period

lemma rad_lt [HeaderFace] {x} (hx : (sheet e).gap x ≤ 0) : rad (sp x) < 0.104 :=
  (sub_nonpos.mp hx).trans_lt (h.header.front.band _ _).2

lemma keyhole_of [HeaderFace] {x} (hx : (sheet e).gap x ≤ 0) : x ∈ keyhole :=
  (h.rad_lt hx).trans (by norm_num)

lemma keyhole_green [Hb.DAGAPI] [HeaderFace] : green e ⊆ keyhole :=
  fun _ hx => h.keyhole_of (h.gap_green hx)

lemma protects [Hb.DAGAPI] :
    Hb.protectedRays e.circuit (baseSite e).i (baseSite e).program ⊆ green e :=
  subset_trans (@Cast.protects (initial e) e.circuit (P e) (width e) (fun _ hi => h.setup.width_nonneg hi))
    subset_union_left

lemma loss : (job e).loss = e.θ.J + 4*e.θ.a + 150 := by
  change e.design.J + (if Hb.Tier.top = .top then _ else _) + 150 = _
  rw [h.legit.depth, ite_eq_left rfl]
  rfl

lemma loss_le : (job e).loss ≤ e.θ.display := by
  rw [h.loss, Turf.display, Turf.xt]
  upar at h.legit.farm.turf.tower

end BaseFacts

section Acquisition

variable [SiteCore] [SiteData] [Stab.Stage] [Requested] [RenderBaseAPI] [StoryAPI] [SiteAssets]

lemma getBase {e} (he : Requested.valid e) : BaseFacts e :=
  .ofRendered (RenderBaseAPI.rendered he)

attribute [local instance] makeThreats in
theorem makeThreatOK [PortAPI] [HeaderFace] [Hb.DAGAPI] [Hb.EndAPI] : ThreatOK where
  valid he := by
    have h := (getBase he).valid
    rwa [(getBase he).period_eq] at h

end Acquisition

/-! ### Reservation targets -/

omit [Base] in
/-- In E we may need a strong reading near the pin ray. -/
def pinMask (e : Env) := Pin.cage (e.K ∩ e.farm.locus)

omit [Base] in
lemma pinMask_sub (e) : pinMask e ⊆ Pin.cage e.K :=
  fun _ hx => hx.1

lemma BaseFacts.pinMask_band [SiteCore] [SiteData] [HeaderFace] {e : Env} (h : BaseFacts e)
    {x} (hx : x ∈ pinMask e) :
    rad (sp x) ∈ Icc 0.169 0.171 :=
  h.legit.farm.sector.band _ hx.2

lemma BaseFacts.pin_mask [SiteCore] [SiteData] [HeaderWorld]
    {e : Env} (h : BaseFacts e) {x}
    (ht : Pin.Tangency (baseShell e).e (baseShell e).P e.K x) :
    Through (baseShell e).e (interior (pinMask e)) 0 x (baseShell e).P := by
  have hK := ht.enclosed.stays (baseShell e).P
  have hL := (h.header.egood.localized _ ht.toUp).stays (baseShell e).P
  refine ⟨hK.lives, fun t ht => ?_⟩
  apply preimage_interior_subset_interior_preimage continuous_sp
  rw [interior_inter]
  exact ⟨hK.mem _ ht, hL.mem _ ht⟩

/-- Bridge reservation. Kept in the covered region (nonpositive gap),
through closure; this way we needn't know wedges for now. -/
def reserve [Layout] (e : Env) : Set (V 4) :=
  Layout.ban e ∩ {x | (sheet e).gap x < 0}

section
variable [Layout]

def preparation (e : Env) : Hb.Aperture :=
  { Hb.Aperture.simple keyhole with keep := fun _ => reserve e }

variable [Layout.Suit] [SiteCore] [SiteData]

structure FloorPlan (e : Env) : Prop extends BaseFacts e where
  web : Cal.Web e.farm e.circuit (baseShell e) (baseSite e).program (port e)
  valid : Threat.Valid (P e) (red e) (makeThreats.threat e)
  layout : @Layout.Valid _ _ _ makeThreats e

namespace FloorPlan
attribute [local instance] makeThreats
variable {e : Env} (h : FloorPlan e)
include h

lemma open_reserve : IsOpen (reserve e) :=
  h.layout.open_ban.inter (isOpen_iff_mem_nhds.mpr fun _ hx =>
    h.setup.dag.setting.valid.radGraph_reg.eventually_neg (mem_univ _) hx)

lemma echo_reserve : EchoSet (P e) (reserve e) := by
  rintro x ⟨hx, hx'⟩ k
  refine ⟨h.layout.per hx k, ?_⟩
  change (sheet e).gap _ < _
  rwa [periodic_shift h.gap_echo]

lemma reserve_gap {x} (hx : x ∈ closure (reserve e)) : (sheet e).gap x ≤ 0 := by
  by_contra! hg
  obtain ⟨y, hyp, -, hyn⟩ := mem_closure_iff_nhds.mp hx _
    (h.setup.dag.setting.valid.radGraph_reg.eventually_pos (mem_univ _) hg)
  exact (show (sheet e).gap y < _ from hyn).not_gt hyp

lemma bridge_reserve : bridge e ⊆ reserve e :=
  fun _ hx => ⟨h.layout.bridge hx, h.gap_bridge hx⟩

lemma open_aperture [HeaderFace] [Hb.DAGAPI] :
    (preparation e).Open (e.job (baseSite e).P) (baseSite e).i (baseSite e).program := by
  have ha : (Hb.Aperture.simple keyhole).Open (e.job (baseSite e).P) (baseSite e).i
      (baseSite e).program :=
    Hb.Aperture.open_simple (open_keyhole.interior_eq.symm ▸ h.protects.trans h.keyhole_green)
  refine ⟨ha.rays, fun n hn t _ => ?_, ha.dirs, ha.guard, ha.pos⟩
  apply h.open_reserve.interior_eq.ge
  exact h.bridge_reserve (Cast.bridge_mem (a := initial e) (c := e.circuit) hn)

lemma green_web : Web (P e) (green e) := h.valid.green
lemma port_bounded : Bornology.IsBounded (sp '' port e) := h.valid.port.bounded
lemma safe : Safe (Layout.fleet e) e.farm (baseShell e) (Layout.Suit.beam e)
    (e.θ.S / 10^15) 0.196 := h.layout.safe

lemma tangent_green :
    closure (Layout.fleet e).lanes ∩ green e ⊆ Ray.source (baseShell e) :=
  h.layout.green

lemma lanes_reserve : Disjoint (closure (Layout.fleet e).lanes) (closure (reserve e)) :=
  h.layout.lanes_ban.mono_right (closure_mono inter_subset_left)

lemma collision_reserve :
    Disjoint (closure (Layout.fleet e).collision) (closure (reserve e)) :=
  h.layout.collision_ban.mono_right (closure_mono inter_subset_left)

lemma collision_green : Disjoint (closure (Layout.fleet e).collision) (green e) :=
  h.layout.collision_green

lemma collision_port : Disjoint (closure (Layout.fleet e).collision) (port e) :=
  h.layout.collision_port

end FloorPlan
end

/-! ### After choosing the command -/

variable [Layout]

structure Placement (e : Env) (c : Cmd) : Prop where
  keyed : Keyed e (baseSite e) c
  rack : c.rack.keep ⊆ reserve e
  pin : e.pinned = true → c.device.Armed (baseSite e).e (baseSite e).P 1 (pinMask e)

@[instance_reducible]
def makeBooth : Booth where
  cmd e := Classical.epsilon (Placement e)
  keep := reserve

variable [Layout.Suit] [SiteCore] [SiteData]

structure Brief [Booth] (e : Env) : Prop extends FloorPlan e, Placement e (Booth.cmd e) where
  keep : Booth.keep e = reserve e

class Briefing [Booth] [Requested] : Prop where
  brief {e} : Requested.valid e → Brief e

theorem makeBoothAPI [Booth] [Requested] [Briefing] : BoothAPI where
  keyed he := (Briefing.brief he).keyed

namespace Brief

open Booth (cmd)

variable [Booth] {e : Env} (h : Brief e)
include h

lemma job_eq : (cmd e).job = job e := by
  rw [job, h.period_eq, h.keyed.job]

lemma loss_allowance : (cmd e).job.loss = e.θ.J + 4*e.θ.a + 150 :=
  h.job_eq.symm ▸ h.toFloorPlan.loss

end Brief

section Acquisition

attribute [local instance] makeThreats makeBooth

variable [HeaderFace] [Hb.DAGAPI]

lemma FloorPlan.setupBooth [KeyAPI] [HeaderWorld]
    {e} (h : FloorPlan e) {x}
    (ht : e.pinned = true → Pin.Tangency (baseShell e).e (baseShell e).P e.K x) :
    Brief e := by
  have l : (e.job (baseShell e).P).loss ≤ e.θ.display := h.period_eq ▸ h.loss_le
  obtain ⟨c, hc, -, keep, pin⟩ := KeyAPI.make h.marks.marked
    (h.display.of_le (by exact_mod_cast l)) ht h.open_aperture .rfl (fun p => h.pin_mask (ht p)) (pinMask_sub e)
  exact ⟨h, Classical.epsilon_spec (p := Placement e)
    ⟨c, hc, iUnion₂_subset keep, fun p => (pin p).toArmed⟩, rfl⟩

variable [Stab.Stage] [Requested] [RenderBaseAPI] [StoryAPI] [SiteAssets]
  [PortAPI] [Hb.EndAPI] [Layout.World]

lemma getPlan {e} (he : Requested.valid e) : FloorPlan e :=
  ⟨getBase he, (getBase he).web, (getBase he).valid, Layout.World.valid he⟩

end Acquisition

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeThreats
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeBooth
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeBoothAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeSentinel
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Optics.makeThreatOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
