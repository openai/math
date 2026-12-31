module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateCausal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamMotion
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# The roof, zones and shore

Geometric setup of Hi: scope testing windows, and geometry inputs to
the lifetime argument for unstable projection.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

/-!
## Roof conditions from the station invariant

Also record coverage of the heart by wedges. In particular, the infinite
regularity results apply at each heart point, even close to red. We don't
need convergence of the whole smooth region under perturbations.
-/

public section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology Cal Branching.Wedge SmoothBranching.Wedge SmoothBranching.Geometry SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Scope

variable {e : Env} {n : ℕ} {b : Scope e n} {M : Mold} {x : V 4}

private lemma off_red (hx : x ∈ b.punctured)
    (ok : (b.τ.slots (x 0)).frame.OK)
    (red : (b.shell.red (x 0)).1 = (b.τ.slots (x 0)).frame.X 0) :
    b.τ.view.coord x ≠ 0 := by
  intro e₀
  change (b.τ.slots _).frame.inv _ = 0 at e₀
  exact hx (by rw [red, ← e₀, ok.X_inv])

private lemma near_D [MoldAPI]
    (hx : x ∈ b.closedInside)
    (hM : M.Built b.s.ref)
    (hn : b.τ.view.coord x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ M.D b.τ.view 2 2 := by
  obtain ⟨ε, _, hf⟩ := hM.fit
  exact (hf.roomy_D (by norm_num) (by norm_num)).isOpen.mem_nhds
    (M.D_subset hM.ok.aligned.valid.weights (by norm_num) (by norm_num) (hM.covers _ hx hn))

variable [SiteCore]

lemma Hut.away (h : b.Hut) (hx : x ∈ b.punctured) :
    b.τ.view.coord x ≠ 0 :=
  off_red hx (h.slot_ok _) (h.red _)

lemma Hut.near_D [MoldAPI] (h : b.Hut) (hM : M.Built b.s.ref)
    (hx : x ∈ b.heart) :
    ∀ᶠ y in 𝓝 x, y ∈ M.D b.τ.view 2 2 :=
  Scope.near_D hx.1 hM (h.away hx.2)

end Scope

variable [SiteCore] [SiteData] [HeaderFace] [Tracks] [Stage]

theorem roof [StoryAPI] [SiteIntro] [HeaderWorld] [Frame.ReadingAPI] [MoldAPI]
    [Sheet.BasinAPI] [Lor.PathCalc]
    [Cusp.Engine] [Gear.Climate] [Wedge.StageAPI] [RegularityAPI] : HutAPI where
  hut {e _ b} ok := by
    have hs := ok.render.bare.story
    have hd : Header e.farm (Cal.cap false) b.shell := hs.posture.header
    have p : b.P = b.shell.P := hs.period
    have radius {x} (hx : x ∈ b.closedInside) : rad (sp x) < 0.12 :=
      (sub_nonpos.mp hx).trans_lt ((hd.front.band _ _).2.trans (by norm_num))
    have reg {x : V 4} (hx : rad (sp x) < 0.12) : Regular b.g x :=
      hd.setting.setup.regular _ ⟨rad_nonneg _, hx.le.trans (by norm_num [Geometry.Sector.R])⟩
    have high : ContDiff ℝ e.θ.display b.g :=
      Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top)
        (fun _ hx => (hs.display.contDiffAt hx).contDiffWithinAt) .i
    have hh : e.θ.a + 20 ≤ e.θ.display := (Nat.add_le_add_left (by decide) _).trans (ample hd.farm.turf)

    have red (t) : (b.shell.red t).1 = (b.τ.slots t).frame.X 0 := by
      have h := hs.aligned.facts.pRay_eq t
      rw [hs.seam, hd.pRay_red] at h
      exact congrArg Prod.fst h.symm
    obtain ⟨_, hL⟩ := ok.render.exists_vocal.exists
    obtain ⟨_, hL'⟩ := hL.exists
    obtain ⟨M, hv, _⟩ := hL' 1 one_pos
    have away {x} (hx : x ∈ b.heart) :=
      Scope.near_D hx.1 hv.built (Scope.off_red hx.2 (hs.aligned.good _).ok (red _))
    exact
      { header := hd
        safety := hs.posture.safety
        innerWard := fun y hy => ⟨0.00001, by norm_num, le_rfl, hd.prism.inner 0 y hy⟩
        period := p
        radius := radius
        regular := reg
        west := hv.west
        step := by
          intro x hx
          have rx := radius hx
          let U := {y : V 4 | rad (sp y) < 0.12}
          have op : IsOpen U := isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
          have st : PDE.PastStep b.g U x := .of_mem_nhds (op.mem_nhds rx)
          refine PDE.PastStep.congr (g := b.g) ?_ (hv.west (rx.le.trans (by norm_num)))
          intro v vt timelike
          refine (st.causal rx high.continuous.continuousWithinAt
            (fun _ hy => (reg hy).sliced) vt timelike).mono fun _ past => ?_
          exact (hd.setting.valid.gap_causal hd.setting.facing past).2 hx
        right := hv.base_on.studio.setup
        high := high
        sliced := fun _ hx => (reg (radius hx)).sliced_near
        sm := fun _ hx => (away hx).mono fun _ => hv.smooth_i
        u_sm := fun _ hx => (away hx).mono fun _ => hv.sounds.away.std_contDiffAt
        hem := ok.render.bare.hem
        ready := ⟨hs.aligned, fun _ _ =>
          high.contDiffAt.of_le (Nat.cast_le.mpr (by omega))⟩
        matched := by
          rw [p]
          exact hd.matched (p ▸ hs.aligned) hs.seam
            (fun _ => high.contDiffAt.of_le (Nat.cast_le.mpr hh))
        red := red }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.roof

end

/-!
## Zones in a roof

Receivers can be followed into the past, senders into the future as far as
needed (through the sheet). We'll also use the larger class of escaping
directions, for which a crossing on red is permitted. Safety supplies
vertices at which **every** direction has this property. This is crucial
for full smoothness of kernels at patch points.
-/

@[expose] public section

namespace Scope
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Filter Set Topology SmoothBranching.Geometry SmoothBranching.Bichar Cal SmoothBranching.Distr
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] Sheet.makeRay

variable {e : Env} {n : ℕ} {b : Scope e n} {x : V 4} {z : Sky} {t u : ℝ}

def room : Set (V 4) := {x | rad (sp x) < 0.12}

def exterior (b : Scope e n) : Set (V 4) := {x | 0 < b.sheet.gap x}

local notation "chamber" => Geometry.shell 0 Sector.R

lemma exterior_eq : b.exterior = b.closedInsideᶜ :=
  Set.ext fun x => (not_le (a := b.sheet.gap x) (b := 0)).symm

lemma room_open : IsOpen room :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma room_chamber : room ⊆ chamber :=
  fun _ hx => ⟨rad_nonneg _, (show rad _ < _ from hx).le.trans (by norm_num [Sector.R])⟩

lemma warm_room : b.warm ⊆ b.punctured ∩ room :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

lemma recv_lives (hz : z ∈ b.recv) (ht : t ≤ z.t) : z.LivesTo b.g t :=
  hz.2.2.1.lives _ ht

lemma segment_iff :
    b.Segment z t ↔ z.t < t ∧ z.ThroughTo b.g b.warm t ∧ (z.atTime b.g t).1 ∈ b.exterior := by
  constructor
  · rintro ⟨hp, _, through, out, sm⟩
    refine ⟨hp, ⟨through.lives, fun s hs => ?_⟩, out⟩
    exact ⟨(through.mem s hs).1, (through.mem s hs).2,
      sm s (by rwa [uIcc_of_le hp.le] at hs)⟩
  · rintro ⟨hp, through, out⟩
    refine ⟨hp, through.livesTo.start.2, through.mono warm_room, out, fun s hs => ?_⟩
    exact (through.raw.mem s (by rwa [uIcc_of_le hp.le])).2.2

lemma Segment.warm (h : b.Segment z t) : z.ThroughTo b.g b.warm t :=
  (segment_iff.mp h).2.1

lemma Segment.send (h : b.Segment z t) : z ∈ b.send :=
  ⟨h.ne, _, h.pos.le, h.through, h.outside⟩

lemma send_iff : z ∈ b.send ↔ ∃ t ≥ z.t,
    z.ThroughTo b.g (b.punctured ∩ room) t ∧ (z.atTime b.g t).1 ∈ b.exterior :=
  ⟨And.right, fun ⟨t, ht, hg, he⟩ => ⟨hg.livesTo.start.2, t, ht, hg, he⟩⟩

lemma Segment.send_along (h : b.Segment z t) (hu : u ∈ Icc z.t t) :
    z.atTime b.g u ∈ b.send := by
  have l := h.warm.sub (by rwa [uIcc_of_le h.pos.le])
  exact send_iff.mpr ⟨t, hu.2, (l.changeStart h.warm).mono warm_room,
    by rw [l.livesTo.comp h.warm.livesTo]; exact h.outside⟩

namespace Hut

variable [SiteCore] (h : b.Hut)
include h

lemma sheet : b.sheet.Valid b.g :=
  h.matched.labeling.choose_spec.valid

lemma facing : ∀ t x, 0 < b.sheet.facing t x := h.matched.facing

lemma periodic : b.sheet.Periodic b.g b.P :=
  h.matched.labeling.choose_spec.periodic

lemma raw : b.sheet.Raw b.g := h.sheet.raw

lemma source : b.sheet.Orbit b.g b.shell.src := h.matched.ns.sourcePole.orbit

lemma sink : b.sheet.Orbit b.g b.shell.sink := h.matched.ns.sinkPole.orbit

lemma gap_red (t) : b.sheet.gap (tx t (b.shell.red t).1) = 0 :=
  h.sheet.gap_pt t _

lemma red_cont : Continuous fun t => (b.shell.red t).1 := by
  simp only [h.red]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have c := (Frame.Slot.cd_X (k := 0) contDiffAt_id (contDiffAt_const (c := 0))
    (z := (b.τ.slots t).frame)).continuousAt
  exact c.comp (f := fun t => (b.τ.slots t).frame) (h.align.hasDerivAt t).continuousAt

lemma punctured_open : IsOpen b.punctured :=
  isOpen_ne_fun continuous_sp (h.red_cont.comp (continuous_apply 0))

lemma warm_open : IsOpen b.warm := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [h.punctured_open.mem_nhds hx.1, room_open.mem_nhds hx.2.1,
    eventually_eventually_nhds.mpr hx.2.2.1, eventually_eventually_nhds.mpr hx.2.2.2]
    with y hy hy' hy'' hy'''
  exact ⟨hy, hy', hy'', hy'''⟩

lemma inside_open : IsOpen b.inside :=
  isOpen_iff_mem_nhds.mpr fun _ hx => h.sheet.radGraph_reg.eventually_neg (mem_univ _) hx

lemma exterior_open : IsOpen b.exterior :=
  isOpen_iff_mem_nhds.mpr fun _ hx => h.sheet.radGraph_reg.eventually_pos (mem_univ _) hx

lemma closedInside_closed : IsClosed b.closedInside :=
  isOpen_compl_iff.mp (exterior_eq ▸ h.exterior_open)

lemma inside_heart : b.inside ⊆ b.heart := by
  intro x (hx : b.sheet.gap x < 0)
  refine ⟨hx.le, fun he => hx.ne ?_⟩
  rw [← tx_sp x, he, h.gap_red]

/-- Once outside, always outside for the lifetime of a ray. -/
lemma once (lu : z.LivesTo b.g u) (lt : z.LivesTo b.g t)
    (hu : (z.atTime b.g u).1 ∈ b.exterior) (le : u ≤ t) :
    (z.atTime b.g t).1 ∈ b.exterior :=
  h.sheet.pos_after h.facing lu lt le hu

end Hut

/-- A crossing, possibly on red. -/
structure Crossing (b : Scope e n) (z : Sky) (u : ℝ) : Prop where
  le : z.t ≤ u
  lives : z.LivesTo b.g u
  gap : b.sheet.gap (z.atTime b.g u).1 = 0
  transverse : b.sheet.defect u (pRay b.g z.t z.phase u) ≠ 0
  pre {s} : z.LivesTo b.g s → s < u → (z.atTime b.g s).1 ∈ b.inside
  post {s} : z.LivesTo b.g s → u < s → (z.atTime b.g s).1 ∈ b.exterior

lemma Crossing.before (c : b.Crossing z u) (ht : t ∈ uIcc z.t u) :
    (z.atTime b.g t).1 ∈ b.closedInside := by
  change b.sheet.gap _ ≤ 0
  obtain e | e := ((uIcc_of_le c.le ▸ ht : t ∈ Icc z.t u).2).eq_or_lt
  · rw [e, c.gap]
  exact (show _ < _ from c.pre (c.lives.sub ht) e).le

lemma Crossing.extends (c : b.Crossing z u) {D : Set (V 4)} (op : IsOpen D)
    (hd : ∀ t ∈ uIcc z.t u, (z.atTime b.g t).1 ∈ D) :
    ∀ᶠ t in 𝓝[>] u,
      z.t < t ∧ z.ThroughTo b.g D t ∧ (z.atTime b.g t).1 ∈ b.exterior := by
  have h : z.ThroughTo b.g D u := ⟨c.lives, hd⟩
  have e : ∀ᶠ t in 𝓝 u, z.ThroughTo b.g D t :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.eventually op)
  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with t ht m
  exact ⟨c.le.trans_lt ht, m, c.post m.livesTo ht⟩

namespace Hut

variable [SiteCore] (h : b.Hut)
include h

lemma crossing (hx : z.1 ∈ b.closedInside) (l : z.LivesTo b.g t) (ht : z.t ≤ t)
    (hg : 0 < b.sheet.gap (z.atTime b.g t).1) :
    ∃ u < t, b.Crossing z u := by
  let f r := (z.atTime b.g r).1
  have c : IsPreconnected (f '' Icc z.t t) :=
    isPreconnected_Icc.image f fun _ hm =>
      (l.sub (by rwa [uIcc_of_le ht])).deriv.continuousAt.fst.continuousWithinAt
  obtain ⟨_, ⟨u, hu, rfl⟩, ha, hb⟩ := isPreconnected_closed_iff.mp c
    _ _ h.closedInside_closed h.inside_open.isClosed_compl
    (fun x _ => (em (x ∈ b.inside)).imp_left fun m => (h.inside_heart m).1)
    ⟨_, ⟨_, left_mem_Icc.mpr ht, by rw [show f z.t = z.1 by simp [f]]⟩, hx⟩
    ⟨_, ⟨_, right_mem_Icc.mpr ht, rfl⟩, hg.asymm⟩
  have e : b.sheet.gap (z.atTime b.g u).1 = 0 := le_antisymm ha (not_lt.mp hb)
  have m := l.sub (by rwa [uIcc_of_le ht])
  have ne := (h.sheet.defect_pRay m l).not.mpr
    (fun d => hg.ne' (Sheet.gap_zero_of_defect d))
  exact ⟨u, hu.2.lt_of_ne (by rintro rfl; exact hg.ne' e), hu.1, m, e, ne,
    fun lives hs => h.sheet.gap_before h.facing m lives hs e.le ne,
    fun lives hs => h.sheet.gap_after h.facing m lives hs e.ge ne⟩

lemma segment (hz : z ∈ b.send) (hx : z.1 ∈ b.closedInside) :
    ∃ t, b.Segment z t := by
  obtain ⟨t, ht, thru, out⟩ := send_iff.mp hz
  obtain ⟨u, hu, c⟩ := h.crossing hx thru.livesTo ht out
  have m := thru.sub (mem_uIcc_of_le c.le hu.le)
  exact ((c.extends h.warm_open fun r hr =>
    h.warm ⟨c.before hr, (m.raw.mem r hr).1⟩).mono fun _ => segment_iff.mpr).exists

lemma segment_open (s : b.Segment z t) :
    ∀ᶠ p : Sky × ℝ in 𝓝 (z,t), b.Segment p.1 p.2 := by
  have c : ContinuousAt (fun p : Sky × ℝ => p.1.t) (z,t) :=
    (Sky.continuous_t.comp continuous_fst).continuousAt
  filter_upwards [c.eventually_lt continuousAt_snd s.pos, s.warm.eventually h.warm_open,
      s.warm.livesTo.continuousAt.fst.eventually (h.exterior_open.mem_nhds s.outside)]
    with p hp g out
  exact segment_iff.mpr ⟨hp, g, out⟩

lemma send_open : IsOpen b.send := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨t, ht, thru, out⟩ := send_iff.mp hz
  let τ (w : Sky) := w.t + (t - z.t)
  have c : Tendsto (fun w => (w, τ w)) (𝓝 z) (𝓝 (z,t)) :=
    tendsto_id.prodMk_nhds (by simpa using (Sky.continuous_t.tendsto z).add_const (t - z.t))
  filter_upwards [c.eventually (thru.eventually (h.punctured_open.inter room_open)),
    c.eventually (thru.livesTo.continuousAt.fst.eventually (h.exterior_open.mem_nhds out))]
    with w g e
  exact send_iff.mpr ⟨τ w, le_add_of_nonneg_right (sub_nonneg.mpr ht), g, e⟩

/-! ### Time translation -/

variable (k : ℤ)

lemma shift_g : Bichar.shift (k * b.P) b.g = b.g := by
  simpa only [zsmul_eq_mul] using Sheet.regionShift_zsmul h.periodic.metric k

lemma shift_sheet : b.sheet.shift (k * b.P) = b.sheet := by
  simpa only [zsmul_eq_mul] using Sheet.shift_zsmul h.periodic.sheet k

lemma shift_gap (x) : b.sheet.gap (x + tx (k * b.P) 0) = b.sheet.gap x := by
  have g := b.sheet.shift_gap (k * b.P)
  rw [h.shift_sheet] at g
  exact (congrFun g x).symm

lemma shift_red (t) : (b.shell.red (t + k * b.P)).1 = (b.shell.red t).1 := by
  rw [h.red, h.red, ← zsmul_eq_mul]
  exact congrArg (fun d => d.X 0) (h.align.periodic.zsmul k t)

lemma shift_punctured (x) : x + tx (k * b.P) 0 ∈ b.punctured ↔ x ∈ b.punctured := by
  change sp _ ≠ (b.shell.red (x 0 + k * b.P)).1 ↔ _
  rw [sp_add, sp_tx, add_zero, h.shift_red]
  rfl

lemma shift_atTime (z : Sky) (t) :
    (z.shift (k * b.P)).atTime b.g (t + k * b.P) = (z.atTime b.g t).shift (k * b.P) := by
  rw [Sky.atTime_shift, h.shift_g]

lemma send : b.Window b.send where
  isOpen := h.send_open
  shift {z} hz k := by
    obtain ⟨t, ht, thru, out⟩ := send_iff.mp hz
    refine send_iff.mpr ⟨_, add_le_add_left ht (k * b.P), ?_, ?_⟩
    · have e (x) : x ∈ b.punctured ∩ room ↔ x + tx (k * b.P) 0 ∈ b.punctured ∩ room := by
        simp only [mem_inter_iff, h.shift_punctured, room, mem_ofPred, sp_add, sp_tx, add_zero]
      rw [Sky.throughTo_shift _ e, h.shift_g]
      exact thru
    · rw [h.shift_atTime]
      change 0 < b.sheet.gap (_ + _)
      rw [h.shift_gap]
      exact out
  dilate {z} hz {r} hr := by
    obtain ⟨t, ht, thru, out⟩ := send_iff.mp hz
    exact send_iff.mpr ⟨t, ht, (Sky.throughTo_dilate hr).mpr thru,
      by rw [Sky.atTime_dilate hr]; exact out⟩

section Receive
variable [Sheet.LabelAPI]

lemma recv_past (hz : z ∈ b.recv) (ht : t ≤ z.t) : z.atTime b.g t ∈ b.recv := by
  have l := recv_lives hz ht
  obtain ⟨hx, hn, a, hs, hk⟩ := hz
  have neg := h.sheet.neg_before h.facing (l.sub left_mem_uIcc) l ht
    (by change (z.atTime b.g z.t).1 ∈ b.inside; rwa [Sky.atTime_self])
  obtain ⟨_, lab⟩ := h.matched.labeling
  have diff {q} (o : b.sheet.Orbit b.g q)
      (ne : b.sheet.label b.g z.t z.phase ≠ q z.t) :
      b.sheet.labelAt b.g z.t z.phase t ≠ q t := by
    unfold Sheet.labelAt
    intro e
    rw [← h.raw.step_inv z.t (lab.label_unit a) t, e, o.step] at ne
    exact ne rfl
  refine ⟨neg, l.finish.2, ?_⟩
  rw [Sky.t_atTime, Sky.phase_atTime, lab.label_ray a l]
  exact ⟨a.approaches_ray l, diff h.source hs, diff h.sink hk⟩

lemma recv_open : IsOpen b.recv := by
  obtain ⟨_, lab⟩ := h.matched.labeling
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨hx, hn, a, hs, hk⟩ := hz
  have c : Tendsto Sky.phaseCLE (𝓝 z) (𝓝 (z.t,z.phase)) :=
    Sky.phaseCLE.continuous.continuousAt
  have d' : Tendsto (fun p : ℝ × Phase => b.sheet.label b.g p.1 p.2)
      (𝓝 (z.t,z.phase)) (𝓝 (b.sheet.label b.g z.t z.phase)) := (lab.label_cd a).continuousAt
  have d := d'.comp c
  have o {q} (hq : b.sheet.Orbit b.g q)
      (ne : b.sheet.label b.g z.t z.phase ≠ q z.t) :=
    (d.prodMk_nhds (((hq.cd h.raw).continuous.comp Sky.continuous_t).tendsto z)).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ne)
  filter_upwards [continuousAt_fst.eventually (h.inside_open.mem_nhds hx),
    continuousAt_snd.eventually_ne hn, c.eventually (lab.approaches_open.mem_nhds a),
    o h.source hs, o h.sink hk] with w hx' hn' a' s' k'
  exact ⟨hx', hn', a', s', k'⟩

lemma recv [Sheet.BasinAPI] : b.Window b.recv where
  isOpen := h.recv_open
  shift {z} hz k := by
    obtain ⟨hx, hn, a, hs, hk⟩ := hz
    refine ⟨?_, hn, ?_⟩
    · change b.sheet.gap (_ + _) < _
      rw [h.shift_gap]; exact hx
    rw [Sky.t_shift, Sky.phase_shift, ← Sheet.approaches_shift, ← Sheet.label_shift,
      h.shift_sheet, h.shift_g, ← zsmul_eq_mul, h.matched.per_src.zsmul, h.matched.per_sink.zsmul]
    exact ⟨a, hs, hk⟩
  dilate {z} hz {r} hr := by
    obtain ⟨hx, hn, a, hs, hk⟩ := hz
    refine ⟨hx, smul_ne_zero hr.ne' hn, ?_⟩
    rw [Sky.t_dilate, Sky.phase_dilate, Sheet.label_rescale _ _ _ _ hr]
    exact ⟨a.approaches_rescale hr, hs, hk⟩

end Receive

/-! ### Patches -/

lemma patch_open : IsOpen {x | b.Patch x} := by
  obtain ⟨_, _, timing⟩ := h.right.timed
  exact h.safety.open_patch.inter timing.isClosed_locus.isOpen_compl

lemma patch_shift {x} (hx : b.Patch x) : b.Patch (x + tx (k * b.P) 0) := by
  refine ⟨?_, (h.right.periodic.locus k).not.mpr hx.2⟩
  have e := h.safety.periodic_patch.zsmul k x
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at e
  rw [h.period, e]
  exact hx.1

lemma patch_radius (hx : b.Patch x) : rad (sp x) < e.farm.rho :=
  h.safety.tube_patch _ hx.1

lemma patch_near (hz : b.Patch z.1) : ∀ᶠ w : Sky in 𝓝 z, b.Patch w.1 :=
  continuousAt_fst.eventually (h.patch_open.mem_nhds hz)

lemma patch_inside [HeaderFace] (hx : b.Patch x) : x ∈ b.inside :=
  sub_neg.mpr <| (h.patch_radius hx).trans <| h.header.farm.rho_lt.trans <|
    lt_trans (by norm_num) (h.header.front.band _ _).1

variable [BeamAPI]

lemma eligible : b.Window b.eligible where
  isOpen := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [h.patch_near hz.1, h.header.beams.sight_nhds hz.2] with w hw e
    exact ⟨hw, e (h.patch_radius hw).le⟩
  shift {z} hz k := by
    refine ⟨h.patch_shift k hz.1, ?_⟩
    rw [h.period]
    exact (h.header.beams.sight_shift k).mpr hz.2
  dilate hz := fun hr => ⟨hz.1, hz.2.of_dir (dir_smul hr _)⟩

lemma O : b.Window b.O where
  isOpen := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [h.patch_near hz.1, h.header.beams.beam_nhds hz.2] with w hw e
    exact ⟨hw, e (h.patch_radius hw).le⟩
  shift {z} hz k := by
    refine ⟨h.patch_shift k hz.1, ?_⟩
    rw [h.period]
    exact (h.header.beams.beam_shift k).mpr hz.2
  dilate hz := fun hr => ⟨hz.1, hz.2.of_dir (dir_smul hr _)⟩

lemma dense : b.eligible ⊆ closure b.O := by
  intro z hz
  refine mem_closure_iff_frequently.mpr fun e => h.header.beams.frequently_beam hz.2 ?_
  have c : Tendsto (fun p => (z.1, p)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (c.eventually e).mono fun _ e hb => e ⟨hz.1, hb⟩

lemma recv_eligible [HeaderFace] (hz : z ∈ b.eligible)
    (hi : Incoming b.shell z.1 z.2) : z ∈ b.recv :=
  let v := h.header.beams.visionI hz.2
  ⟨h.patch_inside hz.1, hz.2.ne, v.approaches, v.nonpolar hi⟩

lemma O_nonempty [HeaderFace] : b.O.Nonempty := by
  let y := tx 0 (b.shell.red 0).1
  have g : b.sheet.gap y ≤ 0 := (h.gap_red 0).le
  have inside : y ∈ chamber := room_chamber (h.radius g)
  have miss : y ∉ e.safety.tent := by
    intro t
    have r := h.safety.tube_tent y t
    exact (h.gap_red 0).not_lt (sub_neg.mpr <|
      (r.trans h.header.farm.rho_lt).trans <| lt_trans (by norm_num) (h.header.front.band _ _).1)
  obtain ⟨x, hx, rails, p, _, _, sight⟩ :=
    h.safety.cover_sight 1 (by simp) y ⟨inside, by norm_num⟩ g miss
  obtain ⟨q, beam⟩ := (h.header.beams.frequently_beam sight).exists
  exact ⟨(x,q), ⟨hx, fun l => h.hem.laid.rails rfl x l rails⟩, beam⟩

lemma avoids (hx : b.Patch z.1) (hn : z.2 ≠ 0) {y}
    (hr : FakeI b.shell z.1 z.2 y) :
    y ∉ b.shell.dirty := by
  obtain ⟨d, dh, ds⟩ : ∃ d : ℝ, |d| = 1 ∧ 0 ≤ d * (y 0 - z.1 0) := by
    rcases le_total 0 (y 0 - z.1 0) with s|s
    · exact ⟨1, by simp, mul_nonneg zero_le_one s⟩
    · exact ⟨-1, by simp, mul_nonneg_of_nonpos_of_nonpos (by simp) s⟩
  exact h.safety.clean _ hx.1 d dh _ _ (RayOn.incidence_iff.mpr
    ⟨rad_dir hn, ds, rayOn_dir.mpr hr⟩)

lemma actual (hx : b.Patch z.1) (hn : z.2 ≠ 0)
    (m : z.ThroughTo b.shell.fi chamber t) :
    z.ThroughTo b.g (chamber \ b.shell.dirty) t ∧
      z.atTime b.g t = z.atTime b.shell.fi t := by
  have v : z.ThroughTo b.shell.fi (chamber \ b.shell.dirty) t :=
    ⟨m.livesTo, fun _ hu =>
      ⟨(m.sub hu).finish, h.avoids hx hn (RayOn.of_through (m.sub hu))⟩⟩
  obtain ⟨w, e⟩ := v.raw.congr fun _ hj =>
    (Shell.notMem_dirty (hj.1.2.trans (by norm_num [Sector.R]))).mp hj.2
  exact ⟨w, congrArg (Sky.ofPhase t) e⟩

variable [HeaderFace] [Sheet.BasinAPI]

lemma patch_end (hx : b.Patch z.1) (hn : z.2 ≠ 0) :
    ∃ t ≥ z.t, z.ThroughTo b.shell.fi chamber t ∧
      (z.atTime b.g t).1 ∈ b.exterior ∧
      ∀ u > t, ¬ z.ThroughTo b.shell.fi chamber u := by
  have hr := h.patch_inside hx
  have r : z.1 ∈ chamber := room_chamber (h.radius (h.inside_heart hr).1)
  have hd : b.sheet.defect z.t (normed z.phase) ≠ 0 := by
    rw [← pRay_self b.g]
    intro e
    have g : b.sheet.gap (z.atTime b.g z.t).1 = 0 := Sheet.gap_zero_of_defect e
    rw [Sky.atTime_self] at g
    exact g.not_lt hr
  obtain ⟨t, ht, m, eq, max⟩ := h.header.arena_f.escape r.2 hn hd
  refine ⟨t, ht, m, exterior_eq.symm ▸ ?_, max⟩
  rw [(h.actual hx hn m).2]
  intro hz
  have a := h.radius hz
  change rad (sp (tx t _)) < _ at a
  rw [sp_tx, eq] at a
  norm_num [Sector.R] at a

lemma patch_through (hx : b.Patch z.1) (hn : z.2 ≠ 0) (t : ℝ) :
    z.ThroughTo b.g chamber t ↔ z.ThroughTo b.shell.fi chamber t := by
  refine ⟨fun m => ?_, fun v => (h.actual hx hn v).1.mono sdiff_subset⟩
  rcases le_total t z.t with ht | ht
  · exact h.header.arena_f.through_past m.start.2 hn _ ht
  obtain ⟨u, hu, v, _, max⟩ := h.patch_end hx hn
  rcases le_or_gt t u with l|l
  · exact v.sub (mem_uIcc_of_le ht l)
  have clean : z.ThroughTo b.g b.shell.dirtyᶜ u :=
    (h.actual hx hn v).1.mono fun _ hy => hy.2
  have near : ∀ᶠ r in 𝓝 u, z.ThroughTo b.g b.shell.dirtyᶜ r :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (clean.eventually b.shell.isClosed_dirty.isOpen_compl)
  obtain ⟨r, ⟨hur, hrt⟩, g⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT l)).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have k : z.ThroughTo b.g (chamber \ b.shell.dirty) r := by
    have a := m.sub (mem_uIcc_of_le (hu.trans hur.le) hrt)
    exact ⟨a.livesTo, fun _ h => ⟨(a.sub h).finish, (g.sub h).finish⟩⟩
  exact (max r hur ((k.raw.congr fun _ hx =>
    ((Shell.notMem_dirty (hx.1.2.trans (by norm_num [Sector.R]))).mp hx.2).symm).1.mono
      sdiff_subset)).elim

lemma patch_escapes (hx : b.Patch z.1) (hn : z.2 ≠ 0) : b.Escapes z := by
  obtain ⟨t, ht, v, out, _⟩ := h.patch_end hx hn
  obtain ⟨u, _, c⟩ := h.crossing (h.inside_heart (h.patch_inside hx)).1
    (h.actual hx hn v).1.livesTo ht out
  obtain ⟨r, hr, thru, e⟩ := (c.extends room_open fun _ hg => h.radius (c.before hg)).exists
  exact ⟨_, hr.le, thru, e⟩

lemma send_eligible (hz : z ∈ b.eligible) (out : Outgoing b.shell z.1 z.2) :
    z ∈ b.send := by
  obtain ⟨t, ht, m, e⟩ := h.patch_escapes hz.1 hz.2.ne
  refine send_iff.mpr ⟨t, ht, ⟨m.lives, fun u hu => ⟨?_, m.mem u hu⟩⟩, e⟩
  exact (h.header.beams.visionI hz.2).misses
    (RayOn.of_through ((m.sub hu).mono room_chamber)) out

lemma zones [Sheet.LabelAPI] : b.Zones where
  inside_open := h.inside_open
  closedInside_closed := h.closedInside_closed
  punctured_open := h.punctured_open
  warm_open := h.warm_open
  inside_heart := h.inside_heart
  heart_warm _ := h.warm
  recv := h.recv
  recv_past hz := h.recv_past hz
  send := h.send
  segment hz hx := h.segment hz hx.1
  segment_open := h.segment_open
  segment_send s := s.send_along
  patch_open := h.patch_open
  patch_shift hx k := h.patch_shift k hx
  patch_inside := h.patch_inside
  eligible := h.eligible
  O := h.O
  O_eligible _ hz := ⟨hz.1, hz.2.sight⟩
  O_dense := h.dense
  O_nonempty := h.O_nonempty
  O_recv _ hz := h.recv_eligible ⟨hz.1, hz.2.sight⟩ hz.2.incoming
  O_send _ hz := h.send_eligible ⟨hz.1, hz.2.sight⟩ hz.2.outgoing
  recv_eligible := h.recv_eligible
  send_eligible := h.send_eligible
  patch_escapes := h.patch_escapes
  patch_through := h.patch_through
  patch_agree hx hn _ m :=
    ⟨(h.actual hx hn m).2, (h.actual hx hn m).1.finish.2⟩

end Hut

end Scope

end

/-!
## Shore of the sheet

For the Life argument. The interior has uniform cone margin, closure the
closed inside. And from outside that closure forward lifetime in the wave
chamber is bounded on each compact set.

These two facts are used together to show that seam-data readings depend
only on data on the closed inside.
-/

section
namespace Scope.Hut
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set Topology SmoothBranching.Geometry Cal
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Env} {n : ℕ} {b : Scope e n} [SiteCore] (h : b.Hut)

/-! ## Interior cone -/

omit [SiteCore] in
private lemma move {f : V 4 → ℝ} {x v : V 4}
    (h : ContDiffAt ℝ 2 f x) (hv : fderiv ℝ f x v < 0) :
    ∀ᶠ p : (V 4 × V 4) × ℝ in 𝓝 ((x, v), 0),
      0 < p.2 → f (p.1.1 + p.2 • p.1.2) < f p.1.1 := by
  have c : Tendsto (fun p : (V 4 × V 4) × ℝ => p.1.1 + p.2 • p.1.2)
      (𝓝 ((x,v),0)) (𝓝 x) := by
    have : Continuous (fun p : (V 4 × V 4) × ℝ => p.1.1 + p.2 • p.1.2) := by fun_prop
    simpa using this.tendsto ((x,v),0)
  have d0 := ((h.continuousAt_fderiv (by decide)).tendsto.comp c).prodMk_nhds
    (continuous_fst.snd.tendsto _)
  have d := ((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ f x,v)).comp d0
  have e : ∀ᶠ p : (V 4 × V 4) × ℝ in 𝓝 ((x,v),0), ∃ r < (0:ℝ),
      HasDerivAt (fun s => f (p.1.1 + s • p.1.2)) r p.2 := by
    filter_upwards [c.eventually (h.eventually (by decide)), d.eventually (gt_mem_nhds hv)]
      with p hp neg
    refine ⟨_, neg, (hp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt p.2 ?_⟩
    simpa using ((hasDerivAt_id' p.2).smul_const p.1.2).const_add p.1.1
  obtain ⟨u, hu, w, hw, sub⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨⟨l,r⟩, ⟨hl,hr⟩, sub'⟩ := (nhds_basis_Ioo _).mem_iff.mp hw
  filter_upwards [continuousAt_fst.eventually (eventually_mem_set.mpr hu),
      continuousAt_snd.eventually (gt_mem_nhds hr)]
    with p hp ht tpos
  have s (t) (h : t ∈ Icc 0 p.2) :=
    sub (a := (p.1,t)) ⟨hp, sub' ⟨hl.trans_le h.1, lt_of_le_of_lt h.2 ht⟩⟩
  have a : StrictAntiOn (fun t => f (p.1.1 + t • p.1.2)) (Icc 0 p.2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun _ t => (s _ t).choose_spec.2.continuousAt.continuousWithinAt) (fun r hr => ?_)
    obtain ⟨v, neg, eq⟩ := s _ (interior_subset hr)
    exact eq.deriv.trans_lt neg
  simpa using a (left_mem_Icc.mpr tpos.le) (right_mem_Icc.mpr tpos.le) tpos

include h

private lemma cone_local {x} (hx : x ∈ b.closedInside) :
    ∀ᶠ p : (V 4 × ℝ) × V 4 in 𝓝 ((0,0),x),
      0 < p.1.2 → p.2 ∈ b.closedInside →
      p.2 + p.1.2 • (p.1.1 - tx 0 (sp p.2)) ∈ b.inside := by
  have c : Continuous (fun p : (V 4 × ℝ) × V 4 => p.1.1 - tx 0 (sp p.2)) :=
    continuous_fst.fst.sub (continuous_const.tx (continuous_sp.comp continuous_snd))
  rcases (show b.sheet.gap x ≤ 0 from hx).lt_or_eq with neg | eq
  · have t := (continuous_snd.add (continuous_fst.snd.smul c)).tendsto ((0,0),x)
    change Tendsto _ _ (𝓝 (x + (0:ℝ) • _)) at t
    rw [zero_smul, add_zero] at t
    exact (t.eventually (h.inside_open.mem_nhds neg)).mono fun _ hz _ _ => hz
  have t := ((continuous_snd.prodMk c).prodMk continuous_fst.snd).tendsto ((0,0),x)
  have reg := h.sheet.radGraph_reg
  have d := reg.cd_gap_zero (mem_univ _) eq
  have ne := reg.sp_ne (mem_univ _) eq
  have ray := RadGraph.fderiv_gap_ray ne (d.differentiableAt (by decide))
  have hv : fderiv ℝ b.sheet.gap x (0 - tx 0 (sp x)) < 0 := by
    have e := tx_smul 0 (angle (sp x)) (rad (sp x))
    rw [mul_zero, rad_smul_angle] at e
    rw [zero_sub, e, map_neg, map_smul, ray, smul_eq_mul, mul_one]
    exact neg_neg_of_pos (rad_pos_iff.mpr ne)
  exact (t.eventually (move d hv)).mono fun _ hu hp hy => (hu hp).trans_le hy

private lemma cone :
    ∀ᶠ p : V 4 × ℝ in 𝓝 (0,0), ∀ x ∈ b.closedInside, 0 < p.2 →
      x + p.2 • (p.1 - tx 0 (sp x)) ∈ b.inside := by
  let C := (fun q => tx q.1 q.2) '' (Icc 0 b.P ×ˢ {x : V 3 | rad x ≤ 0.12})
  have compact : IsCompact (C ∩ b.closedInside) :=
    ((isCompact_Icc.prod (isCompact_rad_le _)).image
      (continuous_fst.tx continuous_snd)).inter_right h.closedInside_closed
  have e : ∀ᶠ p : V 4 × ℝ in 𝓝 (0,0), ∀ x ∈ C ∩ b.closedInside, 0 < p.2 →
      x ∈ b.closedInside → x + p.2 • (p.1 - tx 0 (sp x)) ∈ b.inside :=
    compact.eventually_forall_of_forall_eventually fun _ hx => h.cone_local hx.2
  filter_upwards [e] with p hp x hx ht
  obtain ⟨k, m, -⟩ := existsUnique_add_zsmul_mem_Ico h.pos (x 0) 0
  rw [zero_add, zsmul_eq_mul] at m
  let y := x + tx (k * b.P) 0
  have s : sp y = sp x := by rw [sp_add, sp_tx, add_zero]
  have hy : y ∈ b.closedInside := (h.shift_gap k x).trans_le hx
  have yc : y ∈ C := ⟨(y 0, sp y), ⟨⟨m.1,m.2.le⟩, (h.radius hy).le⟩, tx_sp y⟩
  have m' := hp y ⟨yc, hy⟩ ht hy
  rw [s] at m'
  change b.sheet.gap _ < 0
  rw [← h.shift_gap k, add_right_comm]
  exact m'

public lemma closure_inside : closure b.inside = b.closedInside := by
  refine subset_antisymm (closure_minimal (fun _ m => (h.inside_heart m).1)
    h.closedInside_closed) fun x hx => ?_
  let v := 0 - tx 0 (sp x)
  have c : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.add
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).smul_const v)
  refine mem_closure_of_tendsto c ?_
  have d : Tendsto (fun t : ℝ => ((0:V 4),t)) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  filter_upwards [d.eventually h.cone, self_mem_nhdsWithin] with t ht pos
  exact ht x hx pos

public lemma roomy : ∃ ε > 0, Wedge.Roomy ε b.inside := by
  obtain ⟨ε, pos, m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.cone
  refine ⟨_, pos, h.inside_open,
    fun hx => (h.radius (h.closure_inside ▸ hx)).le.trans (by norm_num), ?_⟩
  intro x hx v hv t ht
  have z : (v + tx 0 (sp x), t) ∈ Metric.closedBall (0,0) ε :=
    by simpa [Prod.dist_eq, abs_of_pos ht.1] using And.intro hv ht.2
  simpa using m z x (h.closure_inside ▸ hx) ht.1

/-! ## Lifetime -/

lemma chamber_causal {x y : V 4}
    (p : (Lor.ofSlice b.τ.I).Causal (Geometry.shell 0 0.133) x y) :
    (Lor.ofSlice b.g).Causal (Geometry.shell 0 Sector.R) x y := by
  obtain ⟨q, c, m, l, r⟩ := p
  refine ⟨q, ⟨c.continuousOn, ?_⟩, m.mono_right ?_, l, r⟩
  · intro f a b' ab i u
    exact c.test_le f ab i fun t ht =>
      ⟨(u t ht).cdAt, fun v g => (u t ht).nonneg v (by
        change (Cone.ofSlice (b.g (q t))).causal v
        rw [h.west (m (i ht)).2]
        exact g)⟩
  · exact fun _ hx => ⟨hx.1, hx.2.trans (by norm_num [Sector.R])⟩

variable [HeaderFace]

lemma outer_radius {z : V 4} (hz : 0 ≤ b.sheet.gap z) :
    0.0995 < rad (sp z) :=
  (h.header.front.band _ _).1.trans_le (sub_nonneg.mp hz)

lemma margin (D : Set (V 3)) (op : IsOpen D)
    (all : ∀ x, tx 0 x ∈ closure b.inside → x ∈ D) :
    ∃ δ > 0, ∀ x ∉ D, rad x ≤ 0.133 → δ ≤ b.sheet.gap (tx 0 x) := by
  let K := {x | rad x ≤ 0.133} ∩ Dᶜ
  have pos {x} (m : x ∈ K) : 0 < b.sheet.gap (tx 0 x) :=
    lt_of_not_ge fun le => m.2 (all x (h.closure_inside.symm ▸ le))
  have compact : IsCompact K := (isCompact_rad_le _).inter_right op.isClosed_compl
  have c : ContinuousOn (fun x => b.sheet.gap (tx 0 x)) K := by
    intro x m
    have sp := rad_pos_iff.mp (lt_trans (by norm_num) (h.outer_radius (pos m).le))
    exact ((h.sheet.radGraph_reg.cd_gap (mem_univ _) sp).continuousAt.comp
      (continuousAt_const.tx continuousAt_id)).continuousWithinAt
  by_cases ne : K.Nonempty
  · obtain ⟨x, m, lo⟩ := compact.exists_isMinOn ne c
    exact ⟨_, pos m, fun y hy r => lo (show y ∈ K from ⟨r,hy⟩)⟩
  · exact ⟨1, one_pos, fun y hy r => False.elim (ne ⟨y,r,hy⟩)⟩

public lemma catch_eventually [Sheet.BasinAPI] (D : Set (V 3)) (op : IsOpen D)
    (all : ∀ x, tx 0 x ∈ closure b.inside → x ∈ D) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : V 4, x 0 = 0 → y 0 = N * b.P →
      (Lor.ofSlice b.τ.I).Causal (Geometry.shell 0 0.133) x y → sp x ∈ D := by
  have only := h.header.only.mono (L := Geometry.shell 0 Sector.R ∩ b.sheet.exterior (-1))
    fun z m => ⟨m.1, h.header.notMem_dirty (le_of_lt (
      h.header.farm.rho_lt.trans (lt_trans (by norm_num)
        (h.outer_radius (by simpa [Sheet.exterior] using m.2)))))⟩
  obtain ⟨δ, pos, low⟩ := h.margin D op all
  obtain ⟨T, top⟩ := h.header.setting.lifetime (.inl rfl) h.header.gentle.gentle_strict only δ pos
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h.pos).eventually
    (eventually_gt_atTop T)] with N big x y hx hy c
  by_contra bad
  have lo := low _ bad c.left_mem.2
  rw [← hx, tx_sp] at lo
  have hi := top _ _ (h.chamber_causal c) (fun _ => lo) (by norm_num)
  rw [hx, hy, sub_zero] at hi
  exact hi.not_gt big

end Scope.Hut
end

/-!
## Choosing a scope

After rendering, spectral separation gives the frame. Also collect
the basic working hypotheses at a scope into `Pod`; most of the macro
operations depend on relatively little about the rendering.
-/

@[expose] public section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Geometry SmoothBranching.Bichar Cal
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable [SiteCore] [Tracks] [Cusp.Engine]
variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

section
variable [SiteData] [Stage] [StoryAPI] [LatchAPI] [PaletteAPI]

theorem chooseScope [StateAPI] [Green.Cold] [Green.Dichotomy]
    {s : Show e.θ} (h : Rendered e false s) :
    ∃ (n : ℕ) (b : Scope e n), b.OK ∧ b.s = s := by
  have v := h.bare.ready
  have h₁ : e.θ.frost ≤ -6 * s.γ := by linarith only [v.warmup, v.gamma]
  have h₂ : -6 * s.γ < -(4 * s.γ) := by linarith only [v.gamma]
  obtain ⟨n, f, r, t, hr, mid, ht, a, c⟩ := v.decks h₁ h₂
  let b : Scope e n := ⟨s, -t, r, f⟩
  have neg : -b.η = t := neg_neg _
  exact ⟨n,b, {
    render := h
    fast := hr
    slack := neg.symm ▸ mid
    rate := lt_neg.mpr ht
    gap := a.gap
    gap' := neg.symm ▸ c.gap
    frame := a.frames
    frame' := neg.symm ▸ c.frames
  },rfl⟩

theorem prepareGeometry [BeamAPI] [HeaderFace] [Sheet.BasinAPI] [Sheet.LabelAPI]
    [StateAPI] [Green.Cold] [Green.Dichotomy] [HutAPI] : GeometryAPI where
  geom h := h.hut.zones
  scope := chooseScope

end

namespace Scope

structure Pod (b : Scope e n) : Prop where
  geom : b.Zones
  hut : b.Hut
  k_zero : b.τ.k = 0
  gold : b.τ.Golden
  fast : -6 * b.τ.γ < b.r
  slack : b.r < -b.η
  rate : 4 * b.τ.γ < b.η
  deck : b.τ.Deck b.r b.f
  deck' : b.τ.Deck (-b.η) b.f

lemma OK.pod [SiteData] [Stage] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] (h : b.OK) : b.Pod := by
  have v := h.render.bare.ready
  have hr : e.θ.frost < b.r := by linarith only [v.warmup, v.gamma, h.fast]
  exact ⟨h.geom, h.hut, h.render.bare.k, h.render.bare.golden, h.fast, h.slack, h.rate,
    ⟨v,hr,h.gap,h.frame⟩, ⟨v,hr.trans h.slack,h.gap',h.frame'⟩⟩

namespace Pod
open scoped SmoothBranching.Ultra.UPar

variable (p : b.Pod)
include p

lemma valid : e.θ.Valid := p.hut.valid
lemma basic : b.τ.Basic := p.gold.toBasic
lemma ready : b.τ.Ready := p.deck.ready
lemma pos : 0 < b.P := p.hut.pos

lemma eta_pos : 0 < b.η := by linarith only [p.ready.gamma, p.rate]

lemma neg : b.r < 0 := p.slack.trans (neg_lt_zero.mpr p.eta_pos)

lemma κ_pos : 0 < b.τ.rates.κ := p.hut.rates_valid.κ_pos
lemma α_pos : 0 < e.θ.α := by upar at p.valid.tower

/-- Rates are far smaller than the working tail-decay rates. -/
lemma slow : -(0.01 * e.θ.α * b.τ.rates.κ) < b.r := by
  have h : 6 * e.θ.α ^ 9 ≤ 0.01 * e.θ.α := by upar at p.valid.tower
  refine lt_of_le_of_lt ?_ p.fast
  rw [Take.γ, neg_mul, ← mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_right h p.κ_pos.le)

lemma gentle : -(0.1 * b.τ.rates.κ) ≤ b.r := by
  have h : 0.01 * e.θ.α ≤ 0.1 := by upar at p.valid.tower
  exact (neg_le_neg (mul_le_mul_of_nonneg_right h p.κ_pos.le)).trans p.slow.le

lemma per_u (k : ℤ) : Function.Periodic b.s.u (k * b.P) := by
  rw [← zsmul_eq_mul]
  exact p.basic.periodic.u.zsmul k

lemma per_slots (k : ℤ) : Function.Periodic b.s.slots (k * b.P) := by
  rw [← zsmul_eq_mul]
  exact p.basic.periodic.q.zsmul k

lemma per_g (k : ℤ) : Function.Periodic b.g (tx (k * b.P) 0) := by
  have h := p.hut.periodic_g.zsmul k
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at h
  exact h

end Pod
end Scope

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.prepareGeometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
