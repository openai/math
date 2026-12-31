module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Placed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.AttachChosen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.FortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment.Alignment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip.Strip
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Plan
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Surface
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Assembly of the runway stages

Use the middle propagation, fortified far tile, and wedges in their
placements on the creased workspace to implement the runway interface.

In particular:

* Use ordinary launch control also in the spatial tail (on the original
  slice only; needed for strip area).
* For the far metric, the fortified extensions provide first derivative
  convergence through the gate; agreement of derivatives on the closed
  corridor suffices.
* Test planning makes no use of run parameters.

## Proof guide

Adapt the manuscript VI outgoing strip argument ("Projecting the fan
onto a distant slice") to SB's two-tile exterior. We only need large
area, not a precise asymptotic. Instead of using laboratory radius
and a global cylinder graph, start in strict black wedges found near
Scri, project onto angular disks there, and extend back to spatial
infinity. The runway is a piece of slice: strips disjoint, acausal,
spacelike, return to the original marking in the tail. We can use C¹
strips at this step. Completing and smoothing for a pilot recut, and
the cost argument itself, are outside this module (see the
`Strip.API`).

Notation within a road (a sequence of placed SB workspaces). In
middle coordinates write a point as (u,z); change z to stereo (t,a),
a angular, t minus log-radius of z. In far coordinates write (Y,z),
y = exp(t) Y. Seam u=1 ↔ Y=G; z labels on the two sides agree out at
sufficiently negative t. Far physical is Y>0. Forward causal advances
in u in middle, t nondecreasing and y nonincreasing in far.

Plan independently of the run sequence:

* `Wedge` contract: for any requested number of strips, get ε>0,
  disjoint angular disks of radius r proportional to ε, and start
  times. Starts at Y=ε over those disks are stably black; running
  down in t at fixed Y=ε stays inside the retention. Also have
  retention of the whole early physical far end.
* `Road`: design ramps Y=Y(t) (rising from ε to G as t decreases)
  and u=u(t) (down from 1 to 0, later in this outward motion).
  They agree on an open plateau on the seam; switch at t=s there.
  Restrict this surface to the strips — a in its disk, t ≤ start.
  To give cost per strip uniformly, require cap
  `‖da‖² < (A r)² g` on nonzero tangents with fixed A.
* `Plan`: the uniform far estimate at reference follows from the
  double-null form, with positive angular block and shift O(Y).
  Keep dY/dt ≥ −Y/2; then y increases strictly with t, y ≤ C ε on
  the strips. First choose A by this estimate, then fix the number
  of strips. The middle ramp can now be made arbitrarily early
  and shallow; sliced spatial end scaling gives even this cap.
  On any road these estimates work eventually by openness on the
  compact part, and by stability under uniform tangential metric
  errors on the rest (u = 0).
* `Surface`: use temporal levels within each tile. Middle clock
  u − u(t): temporal by the tilted-plane estimates. From a point
  with nonnegative clock where t<s, a causal advance in middle stays
  there (strictly positive clock after a nontrivial advance forces
  t<s). By no-ray one can continue to gate; this gives retention via
  the early far end. The far clock exp(t)Y(t) − y is likewise temporal.
  A forward crossing between pieces would first reach the gate still
  at t<s, already on the far clock-zero level; it could not advance
  to another clock-zero point. Tile chain order therefore gives
  acausality. For the alignment test, connect starts to marking in
  reference charts through the region of stable retention: go
  outward within their wedges, then along a column in the early end
  and across the seam (`Alignment.API`). This makes one test to cover
  starts and represent only strict black points (eventually, on any
  road).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section
open SmoothBranching

open Set Filter Topology
open SmoothBranching.World SmoothBranching.Glue SmoothBranching.Middle
open scoped Matrix.Norms.Elementwise

variable {B : SmoothBranching.Middle.Base} {r : Row B}

open SmoothBranching.Lor Cut
open scoped SmoothBranching.Assembly.Target

lemma future [PathTheory] {w : Workspace} (h : w.Good) (v : w.mission.Valid)
    (x) (hx : x ∈ w.hidden) (y) (a : w.g.Chron w.mission.U x y) : y ∈ w.hidden := by
  rw [h.same.chron] at a
  have g := h.good.mono (subset_univ w.mission.U)
  refine ⟨⟨a.right_mem, h.fold_crossing.future_pos
    ((a.causal g).mono (fun _ hz => hz.1.1)) hx.1.2⟩, fun hy => ?_⟩
  obtain ⟨z, ⟨-, q, hq, c⟩, b⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (a.eventually_right g v.isOpen)).exists
  exact hx.2 (subset_closure ⟨hx.1.1, q, hq, (b.mono inter_subset_left).trans c⟩)

lemma regular_closed {p} (hp : p ∈ corridor B) :
    p ∈ closure (interior (corridor B)) := by
  let U := {x : V 4 | sp x ∈ outside B.last ∧ x 0 ∈ Ioo 0 B.G}
  have o : IsOpen U :=
    ((outside_open _).preimage continuous_sp).inter
      (isOpen_Ioo.preimage (continuous_apply _))
  have sub : U ⊆ interior (corridor B) := interior_maximal
    (fun x hx => ⟨hx.1.1, Ioo_subset_Ioc_self hx.2, hx.1.2.le⟩) o
  obtain ⟨b, z, rfl, -⟩ := Far.stereo_cover hp.1
  have e : Tendsto (fun t i => z i - t) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := z i)).sub t
  refine mem_closure_of_tendsto
    (((Far.contDiff_stereo (k := 0) _).continuous.tendsto z).comp e) ?_
  have t : z 1 ≤ B.last := by simpa using hp.2.2
  have y : 0 < z 0 := hp.2.1.1
  filter_upwards [Ioo_mem_nhdsGT y] with s hs
  refine sub ⟨⟨Far.sp_stereo_ne_zero _ _, ?_⟩,
    sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le hp.2.1.2⟩
  rw [← t_eq_L, Function.comp_apply, Far.t_stereo]
  exact (sub_lt_self _ hs.1).trans_le t

lemma deriv_eq {g g' : Met} (he : EqOn g g' (corridor B))
    {p} (hp : p ∈ corridor B) (h : ContDiffAt ℝ 1 g p) (h' : ContDiffAt ℝ 1 g' p) :
    fderiv ℝ g p = fderiv ℝ g' p := by
  refine tendsto_nhds_unique_of_frequently_eq (h.continuousAt_fderiv one_ne_zero)
    (h'.continuousAt_fderiv one_ne_zero)
    ((mem_closure_iff_frequently.mp (regular_closed hp)).mono fun x hx => ?_)
  exact EventuallyEq.fderiv_eq ((isOpen_interior.eventually_mem hx).mono fun _ hy =>
    he (interior_subset hy))

lemma jet {g g' : Met} {f f' : ℕ → Met} {p} (hp : p ∈ corridor B)
    (he : EqOn g g' (corridor B)) (hg : ContDiffAt ℝ 1 g p)
    (hf : ∀ᶠ n in atTop, EqOn (f n) (f' n) (corridor B) ∧
      ∀ x ∈ corridor B, ContDiffAt ℝ 1 (f n) x)
    (t : TendsCAt 1 atTop f' g' p) :
    Tendsto (fun q => f q.1 q.2) (atTop ×ˢ 𝓝[corridor B] p) (𝓝 (g p)) ∧
    Tendsto (fun q => fderiv ℝ (f q.1) q.2) (atTop ×ˢ 𝓝[corridor B] p) (𝓝 (fderiv ℝ g p)) := by
  have le : (atTop : Filter ℕ) ×ˢ 𝓝[corridor B] p ≤ atTop ×ˢ 𝓝 p :=
    prod_mono le_rfl nhdsWithin_le_nhds
  rw [he hp, deriv_eq he hp hg t.contDiffAt]
  refine ⟨(t.tendsto.mono_left le).congr' ?_,
    ((t.tendsto_fderiv le_rfl).mono_left le).congr' ?_⟩
  · filter_upwards [tendsto_fst.eventually hf,
      tendsto_snd.eventually self_mem_nhdsWithin] with q hq m
    exact (hq.1 m).symm
  · filter_upwards [tendsto_fst.eventually hf,
      tendsto_snd.eventually self_mem_nhdsWithin,
      (t.eventually_contDiffAt le_rfl (by decide)).filter_mono le] with q hq m c
    exact (deriv_eq hq.1 m (hq.2 _ m) c).symm

lemma corridor_core : corridor B ⊆ Far.core B.G B.last :=
  fun _ h => ⟨h.1, Ioc_subset_Icc_self h.2.1, h.2.2⟩

lemma phys_eq {g} (h : FortGood B g) :
    EqOn (Far.phys g) (Far.phys (fort B.G g).mat) (corridor B) := by
  intro p hp
  have e : (fort B.G g).mat p = g p :=
    (congrArg Cone.g (h.agree (corridor_core hp))).trans (Far.hExt_pos hp.2.1.1)
  exact congrArg (fun m => (Far.y p)⁻¹ ^ 2 • m) e.symm

lemma y_cd {p} (hp : p ∈ corridor B) :
    ContDiffAt ℝ 1 (fun x => (Far.y x)⁻¹ ^ 2) p :=
  ((Far.contDiffAt_y hp.1).inv (Far.y_pos.mpr hp.2.1.1).ne').pow _

lemma ref_cd [Wedges] (h : Ground B) {p} (hp : p ∈ corridor B) :
    ContDiffAt ℝ 1 (Far.phys B.h) p := by
  obtain ⟨_, _, _, k, g, t, ref⟩ := h.ref
  exact (y_cd hp).smul ((ref.cd p hp.1 ⟨hp.2.1.1.le, hp.2.1.2.trans_lt g⟩
    (hp.2.2.trans_lt t)).of_le (by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) k))

lemma far_cd (h : r.Ok) {p} (hp : p ∈ corridor B) :
    ContDiffAt ℝ 1 r.far p :=
  contDiffAt_const.smul (((h.canopy.ready.vacuum p (corridor_core hp)).self_of_nhds
    hp.2.1.1).2.1.of_le (le_trans (by decide) h.high))

local notation "D" => Deck.ref

section
variable [Run]

lemma launch_close [LaunchBase] [LaunchConvergence] [SmoothBranching.WideAPI]
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z, ‖Run.d n z - LaunchBase.ref z‖ ≤ δ := by
  have k : 0+4 ≤ Launch.order Run.r := by unfold Launch.order; omega
  have cd : ContDiff ℝ (↑(0+4 : ℕ)) LaunchBase.ref :=
    contDiff_iff_contDiffAt.mpr fun z =>
      (LaunchConvergence.tendsC z).contDiffAt.of_le (Nat.cast_le.mpr k)
  obtain ⟨ε, he, close⟩ := WideAPI.close 0 hδ
  filter_upwards [LaunchConvergence.wide,
    LaunchConvergence.tends.eventually (eventually_lt_nhds he)] with n w hn z
  simpa using (close _ ((w.contDiff _).sub cd) ((WideAPI.mono k _).trans_lt hn)
    0 le_rfl z).le

variable [Deck] [DeckOK] [Mids]

lemma mid [MidsOK] : TendsCOn 1 atTop Mids.gm (D).gm ((D).box 1 (D).last) := by
  obtain ⟨_, _, he, _, t, -⟩ := MidsOK.runs
  intro x hx
  exact (t x ((D).box_subset he ⟨hx.1, hx.2.trans DeckOK.geom.last_mid⟩)).of_le
    (by exact_mod_cast (show 1 ≤ Run.r + 4000 by omega))

lemma tail [BaseStation] [LaunchBase] [ECore] [DeckMatch] [Folds] [FoldsOK]
    [TraceOK] [LaunchConvergence] [SmoothBranching.WideAPI] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z, (D).A z < (D).last → 1 / 4 < radClock z →
      ‖sliceMetric (Mids.gm n (tx 0 z)) - sliceMetric ((D).gm (tx 0 z))‖ ≤ δ := by
  filter_upwards [TraceOK.traces, FoldsOK.leg, launch_close hδ] with n tr leg close z ha hz
  have e := (tr (ha.trans DeckOK.geom.last_mid)).trans (leg z hz)
  have e' := (DeckMatch.data (ha.trans DeckOK.geom.gap)).trans (Panel.foldData_leg hz)
  specialize close z
  rw [← e, ← e'] at close
  exact (norm_fst_le _).trans close

end

attribute [local instance] Crease.rear fixedLabels fixedTrims makeWorlds makeSkies

section
open SmoothBranching.Extensions

variable [Run] [Chambers] [Deck] [Mids] [Fars] [Layouts] [Wedges]

def row (n : ℕ) : Row D where
  m := Mids.gm n
  bridge := Fars.bridge n
  len := Mids.c n
  h := Fars.h n
  l := Layouts.L n
  dark := (Worlds.w n).hidden
  k := Run.r + 100
  gi := Chambers.gi n
  ge := Chambers.ge n
  d := Run.d n

lemma far [MidsOK] [FortRef] [FortRun] (g : Ground D)
    (ok : ∀ᶠ n in atTop, (row n).Ok) {p} (hp : p ∈ corridor D) :
    Tendsto (fun q => (row q.1).far q.2) (atTop ×ˢ 𝓝[corridor D] p)
      (𝓝 (Far.phys (D).h p)) ∧
    Tendsto (fun q => fderiv ℝ (row q.1).far q.2) (atTop ×ˢ 𝓝[corridor D] p)
      (𝓝 (fderiv ℝ (Far.phys (D).h) p)) := by
  let f := fun n => Mids.c n ^ 2 • Far.phys (fort (D).G (Fars.h n)).mat
  refine jet (f := fun n => (row n).far) (f' := f) hp (phys_eq FortRef.good) (ref_cd g hp) ?_ ?_
  · filter_upwards [FortRun.good, ok] with n fort on
    exact ⟨fun x hx => congrArg (Mids.c n ^ 2 • ·) (phys_eq fort hx),
      fun x => far_cd on⟩
  · have t : TendsCAt 1 atTop (fun n => Far.phys (fort (D).G (Fars.h n)).mat)
        (Far.phys (fort (D).G (D).h).mat) p :=
      (y_cd hp).tendsCAt.smul
        ((FortRun.phys p ⟨corridor_core hp, hp.2.1.1⟩).of_le (by decide))
    simpa using! (tendsCAt_const (MidsOK.unit.pow 2)).smul t

lemma road [BaseStation] [LaunchBase] [ECore] [DeckMatch] [Folds] [FoldsOK]
    [TraceOK] [LaunchConvergence] [SmoothBranching.WideAPI] [DeckOK] [MidsOK] [FortRef] [FortRun]
    [LayoutsOK] [WedgesOK] [EmitterStart] [PrincipalRun] [PathTheory]
    (g : Ground D) : Road row := by
  have ok : ∀ᶠ n in atTop, (row n).Ok := by
    filter_upwards [LayoutsOK.ok, PrincipalRun.film] with n l f
    exact ⟨l, f.valid, future l.ready.toGood f.valid⟩
  exact ⟨ok, WedgesOK.realized, mid, fun _ => tail, fun _ hp => (far g ok hp).1,
    fun _ hp => (far g ok hp).2⟩

end

lemma ground [Run] [Deck] [Mids] [Fars] [Layouts] [Wedges] [WedgesOK]
    [DeckOK] [RestMass] [DeckStatic] [Model.Chosen] [ReferenceAPI] :
    Ground D := by
  obtain ⟨_, lt, ref⟩ := Model.Chosen.ref
  exact ⟨DeckOK.geom.of_le (by omega) (by decide),
    ⟨_, _, ReferenceAPI.end_static (by omega) DeckOK.geom DeckStatic.tail⟩,
    ⟨_, _, _, by decide, lt, DeckOK.geom.gap, ref⟩, WedgesOK.realized.toOk⟩

/-! ## Success -/

variable [Wedges]

def Success (B : SmoothBranching.Middle.Base) (L : ℝ) (T : Test) : Prop :=
  ∀ R : ℕ → Row B, Road R →
    ∀ᶠ n in atTop, T.hot (R n).X ⊆ (R n).dark ∧ Prospects (R n).X T L

omit [Wedges] in
lemma nonempty_test : Nonempty Test := by
  exact ⟨{ hot := fun _ => ∅
           isOpen := fun _ => isOpen_empty
           subset := fun _ => empty_subset _
           stable := fun _ _ h => h.elim }⟩

@[instance_reducible]
public def plan [Deck] : TestPlan where
  test L := letI := nonempty_test; Classical.epsilon (Success D L)

variable [PathTheory] [PushAPI] [LimitAPI] [SurfaceAPI] [LowerAPI] [Far.FrameAPI]
variable [Alignment.API] [Strip.API]

lemma success [Deck] (g : Ground D) (L : ℝ) :
    Success D L (plan.test L) := by
  let := nonempty_test
  refine Classical.epsilon_spec (p := Success D L) ?_
  obtain ⟨A, hA, make⟩ := Design.plan g
  obtain ⟨N, n⟩ := (Strip.API.prospects L hA).exists
  obtain ⟨P, rfl, rfl, ok, fit⟩ := make N
  obtain ⟨T, t⟩ := Design.test ok
  refine ⟨T, fun R r => ?_⟩
  filter_upwards [fit R r, t R r (fit R r)] with i c hot
  exact ⟨hot.1, n _ _ _ _ c.row.valid ok.band.toOk (c.strip hot.2)⟩

public theorem win [Run] [BaseStation] [LaunchBase] [LaunchConvergence] [SmoothBranching.WideAPI]
    [Chambers] [ECore] [Deck] [DeckOK] [RestMass] [DeckStatic] [DeckMatch] [Model.Chosen]
    [ReferenceAPI] [Folds] [FoldsOK] [Mids] [MidsOK] [TraceOK]
    [Fars] [FortRef] [FortRun] [Layouts] [LayoutsOK]
    [WedgesOK] [EmitterStart] [PrincipalRun] : @Win _ plan :=
  letI := plan
  ⟨fun L => success ground L row (road ground)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Recut.Runway.plan
  BlackHoleFormation.Joint.Recut.Runway.win

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
