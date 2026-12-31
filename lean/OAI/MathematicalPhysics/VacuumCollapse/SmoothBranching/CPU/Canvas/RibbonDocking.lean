module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas.RibbonWheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecResidual

/-!
# Docking: execution of the clean ribbon recipes

Use the station motion to supply the convergence hypotheses
for executing marks (`Hb`) and momentary slots (`Frame`).
Then evaluate phases, charts and inverse charts, and the red fuse
expressions of the clean ribbons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Code Hb Stab Ultra Param Matrix Filter
open Stab.Display (cmd)
open Colors (sample labels)
open Stab.Scope (rates)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology ContDiff

set_option genSizeOf false
set_option genInjectivity false

namespace Docking
open scoped FilterAll Ultra.Grow

open Stab.Venue (site)
open Colors (slot)
open Feas
open scoped FastInstances.Normed

local notation "yy" => Budget.level YY

/-! ## Executing mark samples near generic -/

lemma hole : interior keyhole = keyhole :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).interior_eq

lemma degree : Std ReaderLvl turf.a :=
  ((std_giant (show 0 < 1000 by decide)).map (fun n => 75*n+37)).mono (by decide)

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

abbrev job : Hy Job := (cmd generic).job

variable [Resort]

lemma job_deg : Ev (turf.a = job.a) :=
  Resort.center.locker.mono fun p => by rw [job, p.job]; rfl

lemma jobP : Ev (cal.P = job.P) :=
  Resort.center.locker.mono fun p => (Lock.jobP p).symm

lemma std_job : Std YY job := Resort.station.map fun t => (cmd t).job

lemma std_met : Std YY (site generic).i := Resort.station.map fun t => (site t).i

/-- Reference kit is ready for execution. -/
class Valet [Skill] : Prop where
  ready : Ev ((cmd generic).kit.Ready job)

omit [Cal.SiteCore] [Cal.SiteData] [Channel] [Built] [Cal.BootPlan] [Resort] in
theorem makeValet [Skill] [Studio] [Master] [DeskService] [Cusp.Engine] [Costumer]
    [CostumerAPI] [Spotlight] [MasterCasting] [Accessories] : Valet where
  ready := by
    filter_upwards [Master.generic, MasterCasting.staffed] with _ hg hs
    have h : Primed (Cal.CoreSeed.env.adapt turf) (view generic turf) := by
      rw [hg]
      exact (CostumerAPI.gift hs).primed
    have a := Accessories.ready h
    exact a

section
variable {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

lemma periodic : Ev (Function.Periodic (site s).i (tx job.P 0)) :=
  h.here.ev (std_job.map (fun j (y : Station × Req) =>
    Function.Periodic (site y.1).i (tx j.P 0)))
    (Resort.tour.mono fun p => p.metric.eventuallyPeriodic)

lemma knobs {w : Hy Knob} (hw : Ev (w ∈ job.keys)) :
    NearStd YY ((cmd generic).knobs w) ((cmd s).knobs w) :=
  have z := (std_job.map (fun j => (j.keys : Set Knob))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hw
  h.through _ (z.map (fun w t => (cmd t).knobs w))
    (filter_all _ => (¡Resort.tour).knobs w ¡hw)

lemma slip {n : Hy Node} (hn : Ev (n ∈ job.c.nodes)) : q.slip n ≺[yy] 1 := by
  have z := (std_job.map (fun j => (j.c.nodes : Set Node))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hn
  have e := h.here.lim
    (z.map (fun n (x : Station × Req) => (cmd x.1).slip n)) (.const 0)
    (filter_all _ => ((¡Resort.tour).slip n ¡hn).1)
  have a := e.congr (h.locker.mono fun p => congrFun p.slip n)
  simpa only [sub_zero] using (nearAt_real_iff a.std).mp a.near

lemma scenery [MarkAPI] :
    Bichar.Scenery (3 * job.loss) (site generic).i (interior keyhole) (site s).i := by
  refine Bichar.Scenery.of_limit (gi := fun (x : Station × Req) => (site x.1).i) (a := (s,q))
    (.of_forall (by intro; have := job.loss_bound; omega))
    (std_job.map (fun j => 3 * j.loss)) std_met (.const _)
    (.const fun (x : Station × Req) => (site x.1).i) h.here ?_
  filter_upwards [loss_le, Resort.tour] with _ hl p
  have m := p.metric.mono (interior_subset.trans keyhole_subset_socketRegion)
  have le : 3 * job.loss ≤ depth := by unfold job; omega
  exact {
    op := isOpen_interior
    sliced := fun x hx => (m.base _ hx).sliced
    eventually_sliced := m.sliced
    metric := fun x hx => (m.tends x hx).of_le (Nat.cast_le.mpr (le.trans (Nat.le_add_right _ _)))
  }
end

variable [MarkAPI]

lemma ref_setup [Skill] [Valet] : MarkKit.Reference job (cmd generic).kit keyhole
    (site generic).i (cmd generic).knobs where
  job := std_job
  kit := Resort.station.map fun t => (cmd t).kit
  region := .const _
  metric := std_met
  knobs := Resort.station.map fun t => (cmd t).knobs
  a := degree.congr job_deg
  top := Resort.center.plaid.mono fun p => p.registered.top
  echoes := .of_forall fun x => by
    rw [hole]
    simp only [keyhole, Set.mem_ofPred_eq, sp_add, sp_tx, add_zero]
  works := by
    filter_upwards [Resort.center.locker, loss_le] with _ p hp
    exact p.works.of_le (by change (cmd generic).job.loss ≤ depth; omega)
  ready := Valet.ready
  accepts := Resort.tour.mono fun p => p.keyed.mounted.accepts

end

variable [Session] {p : Precision} {W : Work}

lemma yy_le [Point] (p : Precision) : yy ≤ (plan p).poly :=
  (Budget.level_mono (show YY ≤ TicketLvl by decide)).trans (plan p).stage_le_poly

lemma spC {n : ℕ} [NeZero n] {x : Var (V (n+1))} (cx : Comp (plan p) W x) :
    Comp (plan p) W (sp x) := Comp.pi fun i => cx.app i.succ

omit [Session] in
lemma shadow_key {x y : Hy (V 4)} (h : NearStd YY y x) (hx : Ev (x ∈ keyhole)) :
    Ev (y ∈ socketRegion) := by
  by_contra hy
  have he : Ev (rad (sp y) > 0.130) := (ev_not.mpr hy).mono fun e =>
    lt_of_lt_of_le (by norm_num : (0.130 : ℝ) < 0.133) (le_of_not_gt e)
  have hf := (h.map_const (continuous_rad.comp continuous_sp)).ev
    (.const (· > 0.130)) (he.mono lt_mem_nhds)
  exact (ev_not.mp (hf.mono fun g => show x ∉ keyhole from not_lt_of_ge g.le)) hx

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] [MarkAPI]
variable {q : Var Req} (h : Req.Feasible p W q)

local notation "s" => factory q
include h

omit [MarkAPI] in
lemma lodged [Point] (a : Active W) : Lodged s q :=
  Resort.ticket (h.tiny a)

open Gloss EAlg.Reduced in
lemma oracle [TicketAccess] :
    Bichar.MetricOracle p W (site s).i (interior keyhole) := by
  rw [hole]
  intro w e x cx hx
  have t : Here w (x ∈ socketRegion) :=
    .of fun a => (hx a).1.mono fun b => keyhole_subset_socketRegion b
  have u : Comp (plan p) w (field s x) :=
    (h.mono e).u (cx.app 0) (spC cx) (.of fun a => (t.ev a).mono fun b =>
      show rad (sp x) ≤ 0.133 from le_of_lt b)
  refine (comp_decode u ?_).congr (.of fun a =>
    filter_all _ => (¡((lodged h (a.up e)).plaid)).decoded ¡(t.ev a))
  intro _ a
  obtain ⟨y, hy⟩ := NearStd.of_bounded (hx a).2
  have g := (lodged h (a.up e)).glint hy (shadow_key hy (hx a).1)
  exact ⟨_, g.base.mono fun b => (sliced_decode _).mp b, g.near⟩

variable [TicketAccess] [PeriodExec] [Listen] [Skill] [Valet]

lemma request : MarkKit.Request p W job (cmd generic).kit keyhole
    (site generic).i (cmd generic).knobs (site s).i (cmd s).knobs q.slip where
  ref := ref_setup
  close a := {
    scenery := scenery (lodged h a)
    periodic := periodic (lodged h a)
    knobs hw := knobs (lodged h a) hw
    slip hn := slip (lodged h a) hn
    width {_} _ := (h.wide a).mono fun b => b _
  }
  period := PeriodExec.period.congr (.of fun _ => jobP)
  metric := oracle h
  knobs _ := h.knobs _
  slip {n} hn := (h.slip _).demote_real p fun a =>
    (show q.slip n ≲[yy] 1 from by ugrow [slip (lodged h a) hn]).mono (yy_le p)

end

lemma access_overlap {n : ℕ} {E : Type} [Coords E]
    {f g : Var (V n → E)} {x y : Var (V n)} (a : AccessNear p W f x)
    (h : Here W (f = g ∧ x = y)) : AccessNear p W g y := by
  intro z cz hz
  refine (a cz ?_).congr (h.map fun b => congrFun b.1 _)
  intro _ i
  have e : Ev (dist z x = dist z y) := (h.ev i).mono fun b => congrArg _ b.2
  ugrow [hz i, e]

private lemma lift_access {n : ℕ} {E : Type} [Coords E]
    {r t : Var Sample} (h : Here W (r = t))
    (F : Hy (Sample → V n → E)) (X : Hy (Sample → V n))
    (a : AccessNear p W (F r) (X r)) : AccessNear p W (F t) (X t) :=
  access_overlap (f := F r) (x := X r) (g := F t) (y := X t) a
    (h.map fun e => ⟨congrArg F e, congrArg X e⟩)

lemma access_congr {j : Hy Job} {r t : Var Sample} (a : Sample.Access p W j r)
    (h : Here W (r = t)) : Sample.Access p W j t where
  rate {i} hx := (a.rate hx).congr (h.map (congrArg (fun x : Sample => x.rate i)))
  event {i} hx := (a.event hx).congr (h.map (congrArg (fun x : Sample => x.event i)))
  gate {i} hx := (a.gate hx).congr (h.map (congrArg (fun x : Sample => x.gate i)))
  scale {i} hx := (a.scale hx).congr (h.map (congrArg (fun x : Sample => x.scale i)))
  frame {i} hx := (a.frame hx).congr (h.map (congrArg (fun x : Sample => x.frame i)))
  U {i} hx := lift_access h (·.U i) (·.event i.cord) (a.U hx)
  v {i} hx := lift_access h (·.v i) (·.gate i) (a.v hx)
  linkLat {i} hx := lift_access h (fun z => linkLat j.d z.z i) 0 (a.linkLat hx)
  quotient {i} hx := lift_access h (fun z => quotient j.d z.z i) 0 (a.quotient hx)
  chart {i} hx := lift_access h (·.chart j.d i) 0 (a.chart hx)
  jac {i} hx := lift_access h (fun z => jacmat (z.chart j.d i)) 0 (a.jac hx)

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

/-- FEAS for samples at working stations. -/
class Wrist : Prop where
  access [Session] {p W} {q : Var Req} (h : Req.Feasible p W q) :
    Sample.Access p W job (sample (factory q))

omit [Session] in
theorem makeWrist [Resort] [MarkAPI] [TicketAccess] [Listen] [PeriodExec]
    [Skill] [Valet] [MarkExecAPI] : Wrist where
  access h := by
    refine access_congr (MarkExecAPI.compute (request h)).sample (.of fun a => ?_)
    filter_upwards [(lodged h a).locker, (lodged h a).same] with _ p k
    rw [job, sample, k.kit, k.job, p.slip]

end

/-! ## General HaloExec and derivative tools -/

/-- Inverse of a locally regular chart, via residual search.
The search and residual use centered coordinates, even for
a late mark. -/
lemma inverse {f g : Var (V 4 → V 4)} (c : HaloExec p W f)
    (h : ∀ [Point], Active W → InversePatch J f g) : HaloExec p W g := by
  intro U e x cx hx
  refine Comp.of_halo_residual (plan p) (show YY < TicketLvl by decide)
    .fixed .fixed (fun y => f y - x) (z := 0) (by simp only [norm_zero]; ugrow []) ?_ ?_ ?_
  · intro _ a
    simpa only [sub_zero] using (h (a.up e)).small (hx a)
  · intro _ r y cy hy
    simp only [sub_zero] at hy
    exact (c (r.trans e) cy hy).sub (cx.mono r)
  · intro _ a y hy
    simp only [sub_zero] at hy
    have i := h (a.up e)
    have d := i.gap hy (i.small (hx a))
    have m : Ev (‖f y - f (g x)‖ = ‖f y - x‖) :=
      (i.right.halo_zero (hx a)).mono fun b => by rw [b]
    constructor <;> intro b <;> ugrow [d.1.mono (yy_le p), d.2.mono (yy_le p), m, b]

lemma txC {n : ℕ} [NeZero n] {t : Var ℝ} {x : Var (V n)}
    (ct : Comp (plan p) W t) (cx : Comp (plan p) W x) :
    Comp (plan p) W (tx t x) := by
  refine Comp.pi fun i => ?_
  by_cases h : Ev (i = 0)
  · exact ct.congr (.of fun _ => h.mono fun e => by rw [e, tx_zero])
  · refine (cx.app (Fin.cases (motive := fun _ => Fin n) 0 id i)).congr
      (.of fun _ => (ev_not.mpr h).mono fun e => ?_)
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero e
    rw [← hj, tx_succ]; rfl

lemma axis (j : Hy (Fin 4)) :
    Comp (plan p) W (fun [_i : UIdx] [_q : Query _i] => (Pi.single j 1 : V 4)) := by
  refine Comp.pi fun i => ?_
  by_cases h : Ev (i = j)
  · exact Comp.one.congr (.of fun _ => h.mono fun e => by rw [e, Pi.single_eq_same])
  · exact Comp.zero.congr (.of fun _ => (ev_not.mpr h).mono fun e => by rw [Pi.single_eq_of_ne e])

omit [Session] in
lemma twoJ : Ev (2 ≤ J) :=
  ((Std.const (k := 0) 1).lt_giant (by decide))

lemma pdC {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    (f : Var (V 4 → F)) (x : Var (V 4))
    (c : ∀ y : Var (V 4), Comp (plan p) W y →
      (∀ [Point], Active W → ‖y‖ ≺[yy] 1) → Comp (plan p) W (f (x+y)))
    (jet : ∀ [Point], Active W → ∀ y : Hy (V 4), ‖y‖ ≺[yy] 1 → JetAt yy J 1 f (x+y))
    (j : Hy (Fin 4)) :
    Comp (plan p) W (pd j f x) := by
  have le : yy ≤ Budget.level (plan p).stage := Budget.level_mono (show YY ≤ TicketLvl by decide)
  refine Comp.fderiv f (axis j) ?_ (fun y cy hy => c y cy fun a b => hy a (b.mono le))
  intro _ a y hy
  have h := (jet a y fun b => hy (b.mono le)).of_le twoJ
  exact ⟨h.cd, h.bound.mono (yy_le p)⟩

lemma face {f : Var Face} {o : Var ℝ} (h : ∀ [Point], Active W → Face.Raw f J)
    (done : ∀ [i : UIdx] [Query i], f.complete = f)
    (cen : Comp (plan p) W (f.center - tx o 0))
    (ph : HaloExec p W (fun x => f.phase (f.center + x)))
    (si : HaloExec p W (fun x => f.side (sp f.center + x))) :
    Face.Exec p W o f := by
  have chart : HaloExec p W f.source := by
    intro _ e x cx hx
    simp only [Face.source, Face.chart, Face.uv, sp_add, Pi.add_apply,
      add_sub_cancel_left]
    refine txC (cx.app 0) (txC (ph e cx hx) (si e (spC cx) fun a => ?_))
    have b : Ev (‖sp x‖ ≤ ‖x‖) := .of_forall (norm_sp_le _)
    ugrow [hx a, b]
  refine ⟨cen, ?_, ph, si, chart, inverse (f := f.source) chart fun a => ?_⟩
  · exact Comp.pi (pdC _ _ (fun _ => ph .rfl)
      (fun a _ b => (h a).phase _ (by simpa only [add_sub_cancel_left])))
  · simpa only [done] using (h a).inverse_J

omit [Session] in
lemma both {x y : Hy (V 4)} (hx : ‖x‖ ≺[yy] 1) (hy : ‖y‖ ≺[yy] 1) : ‖x+y‖ ≺[yy] 1 := by
  have b : Ev (‖x+y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_add_le ..)
  ugrow [hx,hy,b]

lemma logic {h : Var Hinge} (ok : ∀ [Point], Active W → Hinge.Logic h)
    (i : HaloExec p W (fun x => h.U (h.mark + x)))
    (o : HaloExec p W (fun x => (h.arm none).chart (h.mark + x))) :
    Hinge.LogicExec p W h := by
  have off : HaloExec p W h.offset :=
    inverse i (fun a => (ok a).inverse)
  have pa : HaloExec p W h.patch := by
    intro _ e x cx hx
    exact o e (off e cx hx) fun a => (ok (a.up e)).inverse.small (hx a)
  refine ⟨off, pa, ?_⟩
  intro U e x cx hx
  simp only [Hinge.jac, FaceJac.fderiv_det_eq]
  refine Comp.abs (Comp.det (Comp.matrix fun j k => ?_))
  simp only [jacmat_apply]
  exact (pdC h.patch x
    (fun _ cy hy => pa e (cx.add cy) (fun a => both (hx a) (hy a)))
    (fun a _ b => (ok (a.up e)).patch.halo_zero (both (hx a) b)) k).app j

omit [Session] in
lemma center_match {F : Type} {z : V 4} {f g : V 4 → F} (h : Matches z f g) (c x : V 4) :
    g (c + z + x) = f (c+x) := by rw [add_right_comm, h]

lemma wrap {F : Type} [Coords F] {f g : Var (V 4 → F)} {z x : Var (V 4)}
    (m : ∀ [i : UIdx] [Query i], Matches z f g)
    (c : HaloExec p W (fun y => f (x+y))) :
    HaloExec p W (fun y => g (x+z+y)) := by
  intro _ e y cy hy
  exact (c e cy hy).congr (.of fun _ => .of_forall (center_match m x y).symm)

/-! ## Socket and logic -/

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] [MarkAPI]
variable {q : Var Req} (h : Req.Feasible p W q)

local notation "s" => factory q

omit [Session] in
lemma socket_job {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    Ev (w ∈ job.c.sockets) :=
  filter_all _ => (¡(Resort.center.plaid)).socket ¡hw

omit [Session] in
lemma gate_job {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Ev (g ∈ job.c.gates) :=
  filter_all _ => (¡(Resort.center.plaid)).gate ¡hg

include h

omit [MarkAPI] in
lemma same : Here W (job = (cmd s).job) :=
  .of fun a => (lodged h a).same.mono fun b => b.job.symm

variable [Wrist]

lemma gate {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W ((sample s).gate g) :=
  (Wrist.access h).gate (gate_job hg)

lemma frame {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W ((sample s).frame g) :=
  (Wrist.access h).frame (gate_job hg)

section
variable {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets))
include hw

lemma event : Comp (plan p) W ((sample s).event w.cord) :=
  (Wrist.access h).event ((socket_job hw).mono fun x => job.c.mem_sockets.mp x)

lemma phase : HaloExec p W (fun x => (sample s).U w ((sample s).event w.cord + x)) := by
  intro _ e x cx hx
  exact (Wrist.access (h.mono e)).U (socket_job hw) (((event h hw).mono e).add cx)
    (fun a => by simpa only [dist_eq_norm, add_sub_cancel_left] using hx a)

lemma sides_c : HaloExec p W (sides basis (cmd s).job.d (sample s) w) := by
  intro _ e x cx hx
  have m : Ev ((∃ a, w = .arm a) ∨ ∃ l k, w = .link l k) :=
    .of_forall (by
      intro
      cases w with
      | arm a => exact .inl ⟨_,rfl⟩
      | link _ _ => exact .inr ⟨_,_,rfl⟩)
  rcases ev_or.mp m with m|m
  · obtain ⟨a,ma⟩ := ev_exists.mp m
    exact Comp.pi fun k => (cx.app ((basis a).succAbove k)).congr
      (.of fun _ => ma.mono fun z => by dsimp only; rw [z]; rfl)
  · obtain ⟨l,m⟩ := ev_exists.mp m
    obtain ⟨k,mk⟩ := ev_exists.mp m
    have hl : Ev (l ∈ job.c.links) :=
      filter_all _ => job.c.link_mem_sockets.mp ((¡mk) ▸ ¡(socket_job hw))
    exact ((Wrist.access (h.mono e)).linkLat hl cx
      (fun a => by simpa only [dist_zero_right] using hx a)).congr
      (.of fun a => filter_all _ => by dsimp only; rw [¡mk, ¡((same (h.mono e)).ev a)]; rfl)

lemma socket [ReadingAPI] [Colors] [Brush] (i : Var ℤ) :
    Face.Exec p W (cal.time i) (Colors.face s w i) := by
  refine face (fun a => ((lodged h a).raw hw i).mono deepJ) (Brush.complete ..) ?_ ?_ ?_
  · simp only [Brush.center, turn, add_sub_cancel_right]
    exact event h hw
  · simp only [Brush.center]
    exact wrap (f := (sample s).U w) (Brush.phase s w i) (phase h hw)
  · simp only [Brush.sp_center, Brush.side]
    change HaloExec p W (fun x => sides _ _ _ _ (_ + x - _))
    simp only [add_sub_cancel_left]
    exact sides_c h hw

end

lemma ins {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    HaloExec p W (fun x => inputs (sample s) g ((sample s).gate g + x)) := by
  intro _ e x cx hx
  exact Comp.pi fun j => phase h (hg.mono fun t => in_mem t j) e cx hx

variable [Colors] [Brush]

lemma logic_at [ReadingAPI] {g : Hy Gate} (he : Ev (g ∈ circuit.emitters)) (i : Var ℤ) :
    Hinge.LogicExec p W (Colors.hinge s g i) := by
  refine logic (fun a => (lodged h a).logic i he) ?_ ?_
  · simp only [Brush.hmark]
    exact wrap (f := inputs (sample s) g) (Brush.ins s g i) (ins h (logic_gate he))
  · have hw : Ev (Socket.arm (.mk g none) ∈ circuit.sockets) :=
      he.mono fun b =>
        let ⟨w,u⟩ := circuit.mem_emitters.mp b
        circuit.arm_mem_sockets.mpr (circuit.mem_arms.mpr ⟨w,fun _ => u⟩)
    have b := (socket h hw i).chart
    simp only [Brush.center_arm] at b
    exact b

end

/-! ## Calibrated red labels -/

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

abbrev seam : Hy (Station → Bichar.Phase) :=
  fun s => Frame.seam (slot turf s)

abbrev units : Hy (Station → Frame.Rates) :=
  fun s => (slot turf s 0).norms

variable [Resort]

section
omit [Session]
variable {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

lemma aligned :
    Ev (Frame.Aligned cal.P (site s).i (rates s) (slot turf s)) :=
  h.locker.mono fun p => Lock.aligned p

lemma units_near : NearStd YY (units generic) (units s) := by
  refine h.through units (Resort.std_turf.map (fun θ t => (slot θ t 0).norms)) ?_
  exact Resort.tour.mono fun p =>
    ((Frame.Slot.contDiff_norms (k := 0)).continuous.tendsto _).comp
      ((Tour.slots p 0).tendsto_apply tendsto_const_nhds)

lemma rates_near : NearStd YY (rates generic) (rates s) :=
  h.through _ (.const rates) (Resort.tour.mono Procession.rates)

lemma seam_near [MarkAPI] : NearStd YY (seam generic) (seam s) := by
  refine h.through seam (Resort.std_turf.map (fun θ t => Frame.seam (slot θ t))) ?_
  filter_upwards [Resort.tour] with _ p
  have e (t) : seam t = Frame.seam (slot labEnv.θ t) := rfl
  rw [e generic, ← Lock.source p.base]
  refine (p.execute.source.tendsto_apply tendsto_const_nhds).congr' ?_
  filter_upwards [p.eventually,p.same] with x l k
  rw [e, ← Lock.source l, k.kit, k.job]

end

variable {q : Var Req} (h : Req.Feasible p W q)
local notation "s" => factory q
include h

lemma seam_units [Listen] [Frame.SlotExecAPI] :
    Frame.DilationRequest p W (units s) where
  comp := (Frame.comp_slot degree (h.slots .zero).fst).norms
  close a := ⟨_, (aligned Resort.center).mono fun m => (m.good 0).ok.normsOK,
    units_near (lodged h a)⟩

variable [MarkAPI] [Frame.ReadingAPI] [TicketAccess] [PeriodExec]

lemma label_req :
    Frame.RedRequest p W turf.a cal.P (site generic).i (interior keyhole)
      (seam generic) (site s).i (seam s) where
  degree := degree
  period₀ := Resort.calendar.map (·.P)
  metric₀ := std_met
  region := .const _
  phase₀ := (seam_near Resort.center).std
  present := (aligned Resort.center).mono fun m => by
    rw [Frame.Present, m.facts.red.facts.read_eq]
    exact m.facts.red
  through := Resort.center.locker.mono fun l => by
    have d := l.accepts.safe.through
    rw [Lock.source l, Lock.jobP l] at d
    exact d
  scenery a := (scenery (lodged h a)).of_le (.of_forall (by intro; omega)) (by
    filter_upwards [job_deg,Resort.center.plaid] with _ e p'
    have t : job.tier = .top := p'.registered.top
    rw [e, Hb.Job.loss, ite_eq_left t]
    omega)
  periodic := .of fun a => (aligned (lodged h a)).mono fun m => m.periodic_g
  fixed := .of fun a => (aligned (lodged h a)).mono fun m => m.facts.red.toFixed
  close a := seam_near (lodged h a)
  period := PeriodExec.period
  metric := oracle h

omit [Frame.ReadingAPI] [PeriodExec] in
lemma dilation [Wrist] {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Comp (plan p) W ((rates s).dil ((sample s).gate g 0)) := by
  have v : Comp (plan p) W (rates s).speed := txC h.rates.fst h.rates.snd.fst
  refine Comp.pi fun j => (((gate h hg).app 0).mul (v.app j)).exp (fun a => ?_)
  have t := lodged h a
  have z : Std YY j := (Std.const Set.univ).of_mem_finite
    (.of_forall (Set.finite_univ)) (.of_forall (Set.mem_univ j))
  refine (((rates_near t).prod (t.gate hg)).map
    (z.map (fun i (x : Frame.Rates × V 4) => Real.exp (x.2 0 * x.1.speed i))) ?_).bound.mono
      (yy_le p)
  refine .of_forall ?_
  intro
  change ContinuousAt (fun x : Frame.Rates × V 4 => Real.exp (x.2 0 * txCLE 2 (x.1.1, x.1.2.1) j)) _
  fun_prop

lemma label [Frame.RedExecAPI] [Frame.SlotExecAPI] [Listen]
    {g : Hy Gate} (hw : Ev (g ∈ circuit.writes))
    {x : Var (V 4)} (cx : Comp (plan p) W x)
    (hx : ∀ [Point], Active W → NearStd YY ((sample generic).gate g) x) :
    Comp (plan p) W (labels turf s x) := by
  refine ((Frame.RedExecAPI.compute (label_req h)).coords (seam_units h) cx ?_).congr ?_
  · intro _ a
    refine ⟨(sample generic).gate g 0, (hx a).std.map (· 0), shift_base (hx a) ?_⟩
    filter_upwards [Resort.center.plaid, hw, aligned Resort.center] with _ m hg b
    exact (m.dye.center (m.write hg)).symm.trans (b.facts.pt _)
  · exact .of fun a => (aligned (lodged h a)).mono fun b => by
      dsimp only [seam,units]
      rw [b.facts.red.facts.read_eq, b.facts.readSlots_eq]

end

omit [Session] in
lemma near_add {x y z : Hy (V 4)} (h : NearStd YY x y) (hz : ‖z‖ ≺[yy] 1) :
    NearStd YY x (y + z) :=
  h.of_close (by simpa only [dist_eq_norm, add_sub_cancel_left])

/-! ## Red fuse -/

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] [MarkAPI]
variable {q : Var Req} (h : Req.Feasible p W q)

local notation "s" => factory q
include h

variable [Wrist] {g : Hy Gate} (hw : Ev (g ∈ circuit.writes))
local notation "X" => Sample.gate (sample s) g
include hw

lemma inv_frame :
    Comp (plan p) W ((sample s).frame g)⁻¹ := by
  have hg := bank_gate hw
  refine (frame h hg).mat_inv (fun a => ?_)
  have d := ((lodged h a).frame hg).map_const continuous_id.matrix_det
  have u := d.order_one (filter_all _ =>
    let m := ¡(Resort.center.plaid)
    m.registered.frame_ne (m.gate ¡hg))
  simp only [id_eq] at u
  simp only [Real.norm_eq_abs]
  ugrow [u.2.mono (yy_le p)]

omit [Wrist] in
lemma affine_near [Point] (a : Active W) {x : Hy (V 4)} (hx : ‖x‖ ≺[yy] 1) :
    dist (affine (sample s) g (X + x)) 0 ≺[yy] 1 := by
  have hg := bank_gate hw
  have t := lodged h a
  have d := t.drift (fun r => affine (sample r) g) (by ustd [Resort.std_gate hg])
    (near_add (t.gate hg) hx)
    (filter_all _ => Tour.affine ¡Resort.tour ((¡(Resort.center.plaid)).gate ¡hg) _)
  exact (shift_base d.value (.of_forall (by intro; rw [affine, sub_self, mulVec_zero]))).close

lemma strip {x : Var (V 4)} (cx : Comp (plan p) W x)
    (hx : ∀ [Point], Active W → ‖x‖ ≺[yy] 1) :
    Comp (plan p) W (quotient (cmd s).job.d (sample s).z g (affine (sample s) g (X+x))) := by
  have r : Comp (plan p) W (affine (sample s) g (X+x)) := by
    simpa only [affine, add_sub_cancel_left] using (inv_frame h hw).mulVec cx
  have c := (Wrist.access h).quotient
    (filter_all _ => (¡(Resort.center.plaid)).write ¡hw) r (fun a => affine_near h hw a (hx a))
  exact c.congr ((same h).map fun b => by dsimp only; rw [b])

local notation "pen" => ink turf s g

variable [Frame.ReadingAPI] [TicketAccess] [PeriodExec]
variable [Frame.RedExecAPI] [Frame.SlotExecAPI] [Listen]

lemma wash_c : HaloExec p W (fun x => wash turf s g (X+x)) := by
  intro _ e x cx hx
  have k := h.mono e
  have hg := bank_gate hw
  have z := label k hw ((gate k hg).add cx)
    (fun a => near_add ((lodged k a).gate hg) (hx a))
  exact Comp.pi fun j => ((dilation k hg).app j).mul (z.app j)

lemma red_V : HaloExec p W (fun x => (pen).V (X+x)) :=
  fun _ e _ cx hx => (wash_c h hw e cx hx).app 0

lemma red_Y : HaloExec p W (fun x => (pen).Y (X+x)) :=
  fun _ e _ cx hx => spC (wash_c h hw e cx hx)

variable [Frame.ZoomAPI]

lemma red_a : Comp (plan p) W (pen).a := by
  have hg := bank_gate hw
  have d : Comp (plan p) W (grad (pen).V X) :=
    Comp.pi (pdC (pen).V X (fun _ => red_V h hw .rfl)
      (fun a _ hy =>
        let t := lodged h a
        (t.redV hw (near_add (t.gate hg) hy)).jet.of_le deepJ))
  have m : Comp (plan p) W ((sample s).frame g)ᵀ := Comp.matrix fun _ _ => (frame h hg).entry _ _
  exact ((m.mulVec d).app 0).inv_of_bound fun a =>
    ((lodged h a).redA hw).bound.mono (yy_le p)

lemma red_B : HaloExec p W (fun x => (pen).B (X+x)) :=
  fun _ e _ cx hx => ((red_a h hw).mono e).mul (strip (h.mono e) hw cx hx)

lemma red_T : HaloExec p W (fun x => (pen).T (X+x)) := by
  intro _ e x cx hx
  exact ((ins h (bank_gate hw) e cx hx).app 0).add
    ((red_V h hw e cx hx).mul (red_B h hw e cx hx))

lemma red_at [Colors] [Brush] (i : Var ℤ) :
    RedFuse.Exec p W (Colors.mark s g i) (Colors.red s g i) := by
  simp only [Brush.mark]
  exact {
    a := by simp only [Brush.redA]; exact red_a h hw
    V := wrap (f := (pen).V) (Brush.redV s g i) (red_V h hw)
    T := wrap (f := (pen).T) (Brush.redT s g i) (red_T h hw)
    B := wrap (f := (pen).B) (Brush.redB s g i) (red_B h hw)
    Y := wrap (f := (pen).Y) (Brush.redY s g i) (red_Y h hw)
  }

end
end Docking

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] [MarkAPI] [ReadingAPI] [Colors] [Brush] [Docking.Wrist]
variable [Frame.ReadingAPI] [TicketAccess] [PeriodExec] [Frame.ZoomAPI]
variable [Frame.RedExecAPI] [Frame.SlotExecAPI] [Listen]

theorem makeColorsExec : ColorsExec where
  socket _ {_ _ _} h {_} hx i := Docking.socket h hx i
  mark _ {_ _ _} h {_} hg i := by
    simp only [Brush.mark, add_sub_cancel_right]
    exact Docking.gate h hg
  frame _ {_ _ _} h {_} hg := by
    simp only [Brush.frame]
    exact Docking.frame h hg
  scale _ {_ _ _} h {_} hg := by
    simp only [Brush.scale]
    exact (Docking.Wrist.access h).scale (Docking.gate_job hg)
  logic _ {_ _ _} h {_} hg i := Docking.logic_at h hg i
  red _ {_ _ _} h {_} hg i := Docking.red_at h hg i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Canvas.Docking.makeValet
  SmoothBranching.CPU.Canvas.Docking.makeWrist SmoothBranching.CPU.Canvas.makeColorsExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
