module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Gleam
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Sweeping out compactified time

At a receive point ("vertex") take a cut in the past. Parametrize
the compactified Hamilton arc up to the cut by a unit interval.
For any parameter, the vertex may be identified with comoving
phase at the parameter (plus time). These charts are smoothly
invertible, also at the endpoint representing −∞.

Under `Sweeps` the beat phase is nonstationary in the charts **in
the momentum variables**, uniformly to the endpoint. This will be
used to gain arbitrary powers without requiring high joint regularity
of the entire amplitude.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

abbrev unitSeg := Icc (0:ℝ) 1

def moment (T r a t : ℝ) := tick T (t+r) * a

lemma moment_mem {T r a t} (ls : t+r < T) (ha : a ∈ unitSeg) :
    moment T r a t ∈ Icc 0 (tick T (t+r)) :=
  ⟨mul_nonneg (tick_pos ls).le ha.1,mul_le_of_le_one_right (tick_pos ls).le ha.2⟩

section
variable (b) (T r : ℝ)

abbrev compactFlow :=
  travel (energy T b.g b.τ.rates b.τ.frame)

/-- Forward chart. Time in the output is *vertex* time, even when
the rest of the sample is infinitely remote. -/
def slide (a : ℝ) (z : Sky) : Sky :=
  Sky.ofPhase z.t (b.loop T z (moment T r a z.t))

lemma slide_t (a z) : (b.slide T r a z).t = z.t := rfl

lemma slide_phase (a z) : (b.slide T r a z).phase = b.loop T z (moment T r a z.t) :=
  Sky.phase_ofPhase ..

/-- Eulerian endpoint from phase. -/
def endpoint (p : ℝ × Phase) : Sky :=
  Sky.ofPhase p.1 (ofComoving b.τ.rates b.τ.frame p.1 p.2)

def rewindInput (T r a : ℝ) (y : Sky) :=
  (moment T r a y.t, y.phase, tick T y.t)

/-- Inverse chart. -/
def rewind (a : ℝ) (y : Sky) : Sky :=
  b.endpoint (y.t, b.compactFlow T |>.flowMap (rewindInput T r a y))

lemma rewind_t (a y) : (b.rewind T r a y).t = y.t := rfl

end

variable [SiteCore] [Tracks] [Cusp.Engine]

structure Canvas (b : Scope e n) (T r : ℝ) (z : Sky) : Prop where
  spire : b.Spire
  recv : z ∈ b.recv
  lt : z.t < T
  neg : r < 0

namespace Canvas
open SmoothBranching.Extensions

variable {z : Sky} {T r : ℝ} (h : Canvas b T r z)
include h

lemma localize : ∀ᶠ y in 𝓝 z, Canvas b T r y := by
  filter_upwards [h.spire.pod.geom.recv.isOpen.eventually_mem h.recv,
    Sky.continuous_t.continuousAt.eventually (gt_mem_nhds h.lt)] with y m l
  exact ⟨h.spire,m,l,h.neg⟩

lemma lives {s} (hs : s ≤ 0) : z.LivesFor b.g s :=
  recv_lives h.recv (add_le_of_nonpos_right hs)

lemma past : z.t + r ≤ z.t := add_le_of_nonpos_right h.neg.le

lemma cut_lt : z.t + r < T := h.past.trans_lt h.lt

lemma cut : flow b.g r z ∈ b.recv :=
  h.spire.pod.geom.recv_past h.recv h.past

lemma cut_cd : ContDiffAt ℝ ∞ (flow b.g r) z := by
  have i := (h.lives h.neg.le).sm (fun s hs => by
    rw [uIcc_of_ge h.neg.le] at hs
    exact h.spire.pod.hut.sm _
      (h.spire.pod.past_heart h.recv (add_le_of_nonpos_right hs.2)))
  exact (via (contDiffAt_id.prodMk contDiffAt_const) i.self_of_nhds :)

lemma arc : Arc T b.g b.τ.rates b.τ.frame z := (h.spire.arc h.recv h.lt).1

lemma sameLoop {u} (hu : u ∈ Icc 0 (tick T (z.t+r))) :
    b.loop T (flow b.g r z) u = b.loop T z u := by
  have e : b.loop T z (tick T (z.t+r)) = start b.τ.rates b.τ.frame (flow b.g r z) := by
    simp [loop,h.arc.eq h.past,start,flow,pass]
  have le := tick_le h.past h.lt
  unfold loop orbit
  rw [← e]
  exact (odeC_good _).flow_flow (h.arc.seg ⟨(tick_pos h.cut_lt).le,le⟩)
    (h.arc.seg ⟨hu.1,hu.2.trans le⟩)

variable {a : ℝ}

lemma mem (ha : a ∈ unitSeg) : moment T r a z.t ∈ Icc 0 (tick T z.t) :=
  Icc_subset_Icc_right (tick_le h.past h.lt) (moment_mem h.cut_lt ha)

lemma slide_cd (ha : a ∈ unitSeg) :
    ContDiffAt ℝ ∞ (Function.uncurry (b.slide T r)) (a,z) := by
  have t := via (x := (a,z)) contDiffAt_snd cd_t
  have d := via (t.add contDiffAt_const) (cd_tick h.cut_lt)
  have m := via (contDiffAt_snd.prodMk (d.mul contDiffAt_fst)) (h.arc.path (h.mem ha))
  exact (via (t.prodMk m) Sky.cd_ofPhase.contDiffAt :)

lemma left (ha : a ∈ unitSeg) : b.rewind T r a (b.slide T r a z) = z := by
  unfold rewind endpoint rewindInput
  rw [slide_t, slide_phase]
  have eq := (odeC_good _).flow_back (h.arc.seg (h.mem ha))
  simp only [compactFlow, Evolution.flowMap, loop, orbit]
  rw [eq,start,h.spire.motion.left, Sky.ofPhase_phase]

lemma end_cd (p) : ContDiffAt ℝ ∞ b.endpoint p := by
  have s := via (x := p) contDiffAt_fst h.spire.frame.contDiffAt
  have e := Bell.cd_phase (x := p) (contDiffAt_const (c := b.τ.rates)) contDiffAt_fst contDiffAt_snd
  have u := (Slot.cd_DX s e.fst).matrix_inv
    ((h.spire.pod.hut.slot_ok _).det_DX_pos _).ne'
  exact (via (contDiffAt_fst.prodMk ((Slot.cd_X s e.fst).prodMk
    (u.matrix_transpose.matrix_mulVec e.snd))) Sky.cd_ofPhase.contDiffAt :)

lemma input_cd : ContDiffAt ℝ ∞ (Function.uncurry (rewindInput T r)) (a,b.slide T r a z) := by
  have t := via (x := (a,b.slide T r a z)) contDiffAt_snd cd_t
  exact (((via (t.add contDiffAt_const) (cd_tick h.cut_lt)).mul contDiffAt_fst).prodMk
    ((via contDiffAt_snd Sky.cd_phase.contDiffAt).prodMk (via t (cd_tick h.lt))) :)

lemma reach (ha : a ∈ unitSeg) :
    rewindInput T r a (b.slide T r a z) ∈ (b.compactFlow T).flowSet := by
  rw [rewindInput, slide_t, slide_phase]
  exact ((odeC_good _).lives_flow (h.arc.seg (h.mem ha))).mpr
    (h.arc.seg (right_mem_Icc.mpr (tick_pos h.lt).le))

lemma rewind_cd (ha : a ∈ unitSeg) :
    ContDiffAt ℝ ∞ (Function.uncurry (b.rewind T r)) (a,b.slide T r a z) := by
  have m := h.mem ha
  have c : ContDiffAt ℝ ∞ (b.compactFlow T).flowMap (rewindInput T r a (b.slide T r a z)) := by
    have d := h.reach ha
    rw [rewindInput, slide_t, slide_phase] at *
    apply (odeC_good _).contDiffAt_flowMap d (by simp) (by simp)
    rw [uIcc_of_le m.2]
    intro u hu
    have g := show u ∈ Icc 0 (tick T z.t) from ⟨m.1.trans hu.1,hu.2⟩
    unfold loop orbit
    erw [(odeC_good _).flow_flow (h.arc.seg m) (h.arc.seg g)]
    exact X_cd (by simp) (h.arc.cd g)
  exact (via ((via contDiffAt_snd cd_t).prodMk (via h.input_cd c)) (h.end_cd _) :)

lemma right (ha : a ∈ unitSeg) :
    ∀ᶠ y : ℝ × Sky in 𝓝 (a,b.slide T r a z), b.slide T r y.1 (b.rewind T r y.1 y.2) = y.2 := by
  refine (h.input_cd.continuousAt.eventually
    ((odeC_good _).isOpen_flowSet.eventually_mem (h.reach ha))).mono ?_
  rintro ⟨u,w⟩ d
  have rwnd : start b.τ.rates b.τ.frame (b.rewind T r u w) =
      (b.compactFlow T).flow (moment T r u w.t) w.phase (tick T w.t) := by
    rw [start,rewind_t,rewind,endpoint,Sky.phase_ofPhase,h.spire.motion.right _ _]
    rfl
  rw [slide, loop, orbit, rwnd, rewind_t,
    (odeC_good _).flow_back (show (b.compactFlow T).Lives (moment T r u w.t) w.phase (tick T w.t) from d),
    Sky.ofPhase_phase]

lemma lab (eq : a = 0) : (b.slide T r a z).phase = b.label z := by
  simp [slide_phase,moment,eq]
  exact h.arc.lab.label_eq.symm

lemma now {s} (hs : s ≤ 0) (eq : tick T (z.t+s) = moment T r a z.t) :
    (b.slide T r a z).phase = start b.τ.rates b.τ.frame (flow b.g s z) := by
  simp [slide_phase, ← eq, loop, h.arc.eq (add_le_of_nonpos_right hs),start,flow,pass]

lemma cut_phase :
    (b.slide T r 1 z).phase = start b.τ.rates b.τ.frame (flow b.g r z) :=
  h.now h.neg.le (by simp [moment])

lemma cut_recover :
    b.endpoint (z.t+r,(b.slide T r 1 z).phase) = flow b.g r z := by
  rw [h.cut_phase]
  change Sky.ofPhase (flow b.g r z).t (ofComoving b.τ.rates b.τ.frame
    (flow b.g r z).t (start b.τ.rates b.τ.frame (flow b.g r z))) = _
  rw [start,h.spire.motion.left,Sky.ofPhase_phase]

end Canvas

def through (b : Scope e n) (ψ : V 4 → ℝ) (T r : ℝ) (y : ℝ × Sky) :=
  ψ (b.rewind T r y.1 y.2).1

omit [Tracks] [Cusp.Engine] [SiteCore] in
lemma vertical_by {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v} (ne : fderiv ℝ g x v ≠ 0) {f : Sky → ℝ} {y}
    (hf : DifferentiableAt ℝ f y)
    (Y : ℝ → Sky) (eq : Y 0 = y) (d : DifferentiableAt ℝ Y 0)
    (along : ∀ᶠ t in 𝓝 (0:ℝ), (Y t).1 = y.1 ∧ f (Y t) = g (x + t • v)) :
    VerticalTest f y := by
  have dg : DifferentiableAt ℝ g x := by
    by_contra h
    exact ne (by rw [fderiv_zero_of_not_differentiableAt h]; rfl)
  have dx : HasDerivAt (fun t => x + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have ax := dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dx (by simp)
  have ay := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 d.hasDerivAt eq.symm
  have a := ay.unique (ax.congr_of_eventuallyEq (along.mono fun _ h => h.2))
  have b := (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt 0 d.hasDerivAt
  have z : (deriv Y 0).1 = 0 := b.unique
    ((hasDerivAt_const _ y.1).congr_of_eventuallyEq (along.mono fun _ h => h.1))
  exact ⟨(deriv Y 0).2, by rwa [← z,Prod.mk.eta,a]⟩

namespace Canvas

variable {z : Sky} {T r : ℝ} (h : Canvas b T r z)
include h

variable {ψ : V 4 → ℝ} (sweep : b.Sweeps ψ z r)
include sweep

lemma through_cd {a} (ha : a ∈ unitSeg) :
    ContDiffAt ℝ ∞ (b.through ψ T r) (a,b.slide T r a z) :=
  via (h.rewind_cd ha).fst ((h.left ha).symm ▸ sweep.sm.self_of_nhds)

lemma through_diff {a} (ha : a ∈ unitSeg) :
    DifferentiableAt ℝ (fun y => b.through ψ T r (a,y)) (b.slide T r a z) :=
  (via (contDiffAt_const.prodMk contDiffAt_id) (h.through_cd sweep ha)).differentiableAt (by simp)

omit sweep in
lemma at_landmark [ZoomAPI] {l : Phase} (g : b.label z = l) {t} (eq : z.t = t) :
    z.1 = b.landmark t l := by
  subst t
  have e := h.arc.lab
  have lab : b.label z = _ := e.label_eq
  rw [g] at lab
  rw [lab]
  exact (congrArg (fun p : Phase => tx z.t p.1)
    (e.facts h.spire.pod.hut.ready).ofLabel_eq).trans (Sky.tx_phase _) |>.symm

omit sweep in
lemma rewind_limit [ZoomAPI] :
    ∀ᶠ y in 𝓝 (b.slide T r 0 z), (b.rewind T r 0 y).1 = b.landmark y.t y.phase := by
  have ha : 0 ∈ unitSeg := left_mem_Icc.mpr zero_le_one
  have i := tendsto_const_nhds (x := (0:ℝ)) |>.prodMk_nhds
    (tendsto_id (x := 𝓝 (b.slide T r 0 z)))
  have m : Tendsto (b.rewind T r 0) (𝓝 (b.slide T r 0 z)) (𝓝 z) := by
    simpa only [Function.uncurry_apply_pair,h.left ha] using!
      (h.rewind_cd ha).continuousAt.tendsto.comp i
  filter_upwards [i.eventually (h.right ha), m.eventually h.localize] with y rt k
  exact k.at_landmark ((k.lab rfl).symm.trans (congrArg Sky.phase rt)) rfl

lemma vertical_limit [ZoomAPI] :
    VerticalTest (fun y => b.through ψ T r (0,y)) (b.slide T r 0 z) := by
  have ha : 0 ∈ unitSeg := left_mem_Icc.mpr zero_le_one
  obtain ⟨v,ne⟩ := sweep.limit
  let L (u : ℝ) := b.label z + u • ((0,v):Phase)
  let Y (u : ℝ) := Sky.ofPhase z.t (L u)
  have dy : DifferentiableAt ℝ Y 0 :=
    (via (contDiffAt_const.prodMk (contDiffAt_const.add
      (contDiffAt_id.smul contDiffAt_const))) Sky.cd_ofPhase.contDiffAt).differentiableAt
      (show (1:ℕ∞ω) ≠ 0 by simp)
  have eq : Y 0 = b.slide T r 0 z := by
    simp only [Y,L,zero_smul,add_zero,← h.lab rfl]
    exact Sky.ofPhase_phase (b.slide T r 0 z)
  refine vertical_by ne (h.through_diff sweep ha) Y eq dy ?_
  have y : Tendsto Y (𝓝 0) (𝓝 (b.slide T r 0 z)) := eq ▸ dy.continuousAt
  filter_upwards [y.eventually h.rewind_limit] with u e
  constructor
  · rw [← eq]
    simp [Y,L,Sky.ofPhase]
  · rw [through,e]
    simp only [Y,Sky.phase_ofPhase,Sky.t_ofPhase]
    rfl

lemma vertical_finite {a s} (ha : a ∈ unitSeg) (le : s ≤ r)
    (now : tick T (z.t+s) = moment T r a z.t) :
    VerticalTest (fun y => b.through ψ T r (a,y)) (b.slide T r a z) := by
  obtain ⟨v,ne⟩ := sweep.finite s le
  have hs := le.trans h.neg.le
  let W (u : ℝ) := flow b.g s z + u • ((0,v):Sky)
  let Y (u : ℝ) := Sky.ofPhase z.t (start b.τ.rates b.τ.frame (W u))
  have w : W 0 = flow b.g s z := by simp [W]
  have dw : ContDiffAt ℝ ∞ W 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have x (u) : (W u).1 = (flow b.g s z).1 := by simp [W]
  have dy : ContDiffAt ℝ ∞ Y 0 :=
    via (contDiffAt_const.prodMk (via dw (cd_start h.spire.frame (h.spire.pod.hut.slot_ok _))))
      Sky.cd_ofPhase.contDiffAt
  have eq : Y 0 = b.slide T r a z := by
    unfold Y; rw [w,← h.now hs now]
    exact Sky.ofPhase_phase (b.slide T r a z)
  refine vertical_by ne (h.through_diff sweep ha) Y eq (dy.differentiableAt (by simp)) ?_
  have rev := (h.lives hs).rev
  have m : Tendsto W (𝓝 0) (𝓝 (flow b.g s z)) := w ▸ dw.continuousAt
  have k : Tendsto (fun u => flow b.g (-s) (W u)) (𝓝 0) (𝓝 z) :=
    (h.lives hs).back ▸ rev.diff.continuousAt.tendsto.comp m
  filter_upwards [k.eventually h.localize,m.eventually rev.eventually_fixed] with u g l
  have wt : (W u).t = z.t + s := congrFun (x u) 0
  constructor
  · rw [← eq]
    simp only [Y,w,Sky.ofPhase,start,comoving,Rates.dilPhase,wt,Slot.back,Sky.phase,x]
    rfl
  · have t : (flow b.g (-s) (W u)).t = z.t := by
      change (W u).t + -s = _
      rw [wt,add_neg_cancel_right]
    have back : flow b.g s (flow b.g (-s) (W u)) = W u := by simpa only [neg_neg] using! l.back
    have sl : b.slide T r a (flow b.g (-s) (W u)) = Y u :=
      Sky.ext_t t (by unfold Y; rw [g.now hs (by rw [t,now]),back,Sky.phase_ofPhase])
    simp only [through,← sl,g.left ha]
    rfl

theorem vertical [ZoomAPI] {a} (ha : a ∈ unitSeg) :
    VerticalTest (fun y => b.through ψ T r (a,y)) (b.slide T r a z) := by
  rcases ha.1.eq_or_lt with ea|pos
  · subst a; exact h.vertical_limit sweep
  let t := time T (moment T r a z.t)
  have le : t ≤ z.t + r :=
    time_le (mul_pos (tick_pos h.cut_lt) pos) (moment_mem h.cut_lt ha).2
  exact h.vertical_finite sweep ha (show t - z.t ≤ r by linarith)
    (by rw [show z.t + (t - z.t) = t by ring]; exact tick_time)

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
