module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifySearch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumStageAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp.DampExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalBootExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Score evaluation on trial representatives

Implements `ScoreAPI`, completing the test computation for Vq.

* `Bus`: shared data packaging a trial equipped for score
  evaluation, with the analogous settings at the press.
* Jet access in a chamber via accessible global representative.
* Field equation tests (including sensor-actuator system,
  detuning and impulse forcing); also the overlap test.
* Peak search via box maximization in polar coordinates.
* `Bus.score` given feasible cusp player readings on any bus
  and feasible meter measurements on this bus.
* `Bus.plays`: reading the lens by jets; computing on pulsed tape;
  cusp player.
* `Bus.measures`: optional pin device, marks and allocations. Meter execution
  takes some setup: metric convergence, requests at the actual
  press, and trial evaluation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.UPar

open Ultra Feas Ground CPU Param EAlg Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Weyl.Fast

local notation "H" => plan Precision.high

/-! ## Setting up a test -/

structure Booth [Cusp.Engine] {θ : Turf} (s : Console θ) : Prop where
  live : s.Live ⊤
  east : Ha.StudioE s.east s.xi s.cap s.v ⊤ s.P
  cap : s.cap = 0.196
  cut : ∃ q : ℚ, s.cut = q
  simple : s.damp.Simple s.P

abbrev S [Studio] [UIdx] := press.base

section
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W U : Work}

/-- Trial, settings and access. -/
structure Bus (W : Work) where
  q : Var Req
  l : Hy Pulse
  η : Var Tilt
  x : Vars (Trial press)
  C : Hy ℝ
  r : Hy ℝ
  stdC : Std YY C
  tiny : r ≺[Budget.level YY] 1
  ready : Here W (x.Ready (call q) l dial C r)
  access : Access W x
  req : Req.Feasible .low W q
  pulse : Admits l
  tilt : TiltCost W η
  booth : Ev (Booth S)
  machine : Std YY Studio.machine
  period : Comp H W S.P
  west : Ha.EvalSetup H W S.setup
  east : Ha.EvalSetup H W S.east
  valid : Here W (S.east.Valid S.P (x.xi (call q)))
  slots (n : Hy ℤ) (j : Hy ℕ) : Comp H W (x.xi (call q) n j)
  knobs (k : Hy Hb.Knob) : Comp H W (x.knobs (call q) k)
  page ⦃U : Work⦄ (r : U ⊒[model] W) (y : Var (V 3)) (cy : Comp H U y) :
    Comp H U (x.tape (call q) y)
  rates : Comp H W (press.feed Studio.issue q).rates

def Bus.mono (b : Bus W) (e : U ⊒[model] W) : Bus U :=
  { b with
    ready := b.ready.mono e
    access := {
      ctrl := b.access.ctrl.mono e
      west := fun _ i => b.access.west (i.trans e)
      v := fun _ i => b.access.v (i.trans e) }
    req := b.req.mono e
    tilt := b.tilt.mono e
    period := b.period.mono e
    west := b.west.mono e
    east := b.east.mono e
    valid := b.valid.mono e
    slots := fun n j => (b.slots n j).mono e
    knobs := fun k => (b.knobs k).mono e
    page := fun _ i => b.page (i.trans e)
    rates := b.rates.mono e }

namespace Bus

variable (b : Bus W)

abbrev w : Var Call := call b.q
abbrev a : Vars (Trial press) := b.x.canon
abbrev scene : Var Ha.Scene := S.east.expand (b.a.xi b.w)

include b in
lemma std {E : Type*} (f : ∀ θ : Turf, Console θ → E) : Std YY (f turf S) :=
  turfYY.map₂ b.machine (fun t m => f t (m t).base)

lemma safe : Here W (b.a.Safe b.w b.l dial b.C b.r) := here_all (¿b.ready).safe

end Bus
end

abbrev environ [Cal.CoreSeed] [UIdx] := Cal.CoreSeed.env.adapt turf

section
variable [Studio] [Cusp.Engine] [DeskService]

section
variable [Pressing] [Tracks] [Gear.Climate] [DeskMaker]

lemma equipped :
    Ev (Equipped S press.desk.n press.desk.r press.desk.recipe press.desk.plant) :=
  Pressing.packed.mono fun h => DeskMaker.equipped h.works
end

variable [Cal.CoreSeed] [Costumer] [Spotlight] [CostumerAPI] [MasterCasting]

lemma primed : Ev (Primed environ S) :=
  MasterCasting.staffed.mono fun h => (CostumerAPI.gift h).primed

variable [Pressing] [Tracks] [Gear.Climate] [DeskMaker]
variable [Hb.Skill] [Accessories] [Stage] [Cal.SiteCore] [Cal.SiteData] [PrimedAPI] [StoryAPI]

lemma booth : Ev (Booth S) := filter_all _ =>
  let p := ¡primed
  let e := ¡equipped
  let h := p.rendered.bare
  ⟨e.tuned.toLive, e.union.studio, h.story.cap, h.hem.rational, p.simple⟩

variable [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master]
  [Page.Alphabet] [Ha.Recorder] [MasterSimple] [StockParams] [Ha.RecordPlay] [Page.Copy]
  [Session] {W : Work}

abbrev Bus.due (b : Bus W) : Var ℝ := b.a.score b.w b.l dial b.η

lemma via_bus {q : Var Req} {l : Hy Pulse} {η : Var Tilt} {x : Vars (Trial press)}
    (h : Probe W q l η x) (exe : ∀ b : Bus W, Comp H W b.due) :
    Comp H W (x.canon.score (call q) l dial η) := by
  obtain ⟨C,r,s,t,f⟩ := h.ready
  have p := (press_std (fun _ p => p.base.P)).mono YY_le_TicketLvl
  exact exe {
    q := q
    l := l
    η := η
    x := x
    C := C
    r := r
    stdC := s
    tiny := t
    ready := f
    access := h.toAccess
    req := h.req
    pulse := h.pulse
    tilt := h.tilt
    booth := booth
    machine := Master.std_machine
    period := period
    west := Ha.RecordPlay.record _ _
      (MasterSimple.preset.mono fun h => h.west)
      ((press_std (fun _ p => p.base.setup)).mono YY_le_TicketLvl) p period
    east := Ha.RecordPlay.record _ _
      (MasterSimple.preset.mono fun h => h.east)
      ((press_std (fun _ p => p.base.east)).mono YY_le_TicketLvl) p period
    valid := here_all (((¡Pressing.packed).routed _).blend _).valid
    slots := comp_xi h.ctrl
    knobs := comp_knobs h.ctrl
    page := fun _ i _ cy => comp_page (h.ctrl.mono i) cy
    rates := rates h.req _ }
end

/-! ## Jet access through a global representative -/

section
variable {P : Plan} {W : Work}

lemma space {z : Var (V 4)} (cz : Comp P W z) : Comp P W (sp z) :=
  .pi_fixed fun i => cz.app i.succ

lemma coords4 {t : Var ℝ} {y : Var (V 3)} (ct : Comp P W t) (cy : Comp P W y) :
    Comp P W (tx t y) := by
  refine .pi_fixed ?_
  intro i
  cases i using Fin.cases with
  | zero => simpa only [tx_zero] using ct
  | succ i => simpa only [tx_succ] using cy.app i
end

lemma cube_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {k j : ℕ} {r}
    (hf : Gauge.ofNorm.cube k univ f r) (hj : j < k) (x : E) :
    ContDiffAt ℝ j f x ∧ jnorm j f x ≤ r :=
  let g := Gauge.cube_of_le hf hj
  ⟨(contDiffOn_univ.mp (cube_contDiffOn g isOpen_univ)).contDiffAt,
   cube_jnorm g isOpen_univ (mem_univ x)⟩

local notation "L" => Budget.level YY

def InBox (W : Work) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Var (V 4 → E)) : Prop :=
  ∀ [Point], Active W → ∀ x : Hy (V 4), JetAt L (bar turf 780) 1 f x

lemma inBox {W : Work} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Var (Ground E)} {r : Hy ℝ} (hr : Std YY r)
    (h : Here W (Iso (bar turf 790) univ u r)) : InBox W u.uncurry :=
  fun a x => .of_bound hr.level_bound (filter_all _ =>
    cube_at ¡(h.ev a) (by upar at (¡turf_valid).tower) x)

lemma paid_pds [Session] {W : Work}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    {u v : Var (V 4 → E)} (hu : InBox W u) (hv : InBox W v)
    (sample : ∀ x : Var (V 4), Comp H W x → Comp H W (u x))
    {K : Hy (Set (V 3))} (d : Ev (UniqueDiffOn ℝ K))
    (e : Here W (EqOn u v {z | sp z ∈ K}))
    {z : Var (V 4)} (cz : Comp H W z) (ok : Here W (sp z ∈ K))
    {l : Hy (List (Fin 4))} (sl : Std YY l)
    (h : Ev (2*l.length ≤ bar turf 780)) :
    Comp H W (pds l v z) := by
  have c : Comp H W (pds l u z) :=
    Comp.pds u (sl.mono YY_le_TicketLvl)
      (fun a _ _ => ((hu a _).of_le h).mono_budget (scale _))
      (fun _ cy _ => sample _ (cz.add cy))
  refine c.congr (Here.of fun a => ?_)
  have t := h.mono fun h => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h
  filter_upwards [d,e.ev a,ok.ev a, ((hu a z).of_le t).cd, ((hv a z).of_le t).cd]
    with _ dk he hz cu cv
  have k := Ha.uniqueDiffOn_sp dk
  rw [pds_eq_iteratedFDeriv cu, pds_eq_iteratedFDeriv cv,
    ← iteratedFDerivWithin_eq_iteratedFDeriv k cu hz,
    ← iteratedFDerivWithin_eq_iteratedFDeriv k cv hz,
    iteratedFDerivWithin_congr he hz]

section
variable [Session] {W U : Work}

/-- A field with raw representative and through-boundary access. -/
structure Pane (W : Work) (K : Hy (Set (V 3))) (u v : Var Field) : Prop where
  raw : InBox W u.uncurry
  canon : InBox W v.uncurry
  same : Here W (EqOn u.uncurry v.uncurry {z | sp z ∈ K})
  ud : Ev (UniqueDiffOn ℝ K)
  eval ⦃U : Work⦄ (e : U ⊒[model] W) (z : Var (V 4)) (cz : Comp H U z) :
    Comp H U (u.uncurry z)
  good [Point] (a : Active W) (z : Hy (V 4)) :
    Ev (sp z ∈ K) → Warm Reduced.Good (v.uncurry z)

namespace Pane
variable {K : Hy (Set (V 3))} {u v : Var Field} (h : Pane W K u v)
include h

lemma mono (e : U ⊒[model] W) : Pane U K u v where
  raw a := h.raw (a.up e)
  canon a := h.canon (a.up e)
  same := h.same.mono e
  ud := h.ud
  eval _ i := h.eval (i.trans e)
  good a := h.good (a.up e)

lemma bound [Point] (a : Active W) (z : Hy (V 4)) :
    Ev (ContDiffAt ℝ 2 v.uncurry z) ∧ Lim ‖WJ.j2 v.uncurry z‖ := by
  have q := (h.canon a z).of_le (j := 2) (turf_valid.mono fun t => by upar at t.tower)
  constructor
  · simpa using q.cd
  · apply JetAt.val (k := 0)
    exact .prodMk
      (.prodMk (q.of_le (.of_forall (by intro; decide)))
        (.pi fun i => .pd i (q.of_le (.of_forall (by intro; decide)))))
      (.pi fun i => .pi fun j => .pd i (.pd j q))

lemma jets {z : Var (V 4)} (cz : Comp H W z) (ok : Here W (sp z ∈ K)) :
    Comp H W (WJ.j2 v.uncurry z) := by
  have c (l : List (Fin 4)) (m : l.length ≤ 2) :=
    paid_pds h.raw h.canon (h.eval .rfl) h.ud h.same cz ok (.const l)
      (turf_valid.mono fun t => (Nat.mul_le_mul_left 2 m).trans (by upar at t.tower))
  exact .pair
    (.pair (c [] (by decide)) (.pi_fixed fun i => c [i] (by simp)))
    (.pi_fixed fun i => .pi_fixed fun j => c [i,j] (by simp))

lemma feed (s : Var Ha.Scene) (e : Here W (receiver s ⊆ {z | sp z ∈ K}))
    (t : Var ℝ) : CPU.Feed .high W t s v where
  bound a z _ m :=
    ⟨(h.bound a z).1,(h.bound a z).2,h.good a z (filter_all _ => (¡(e.ev a)) ¡m)⟩
  eval _ i _ cz _ m := ((h.mono i).jets cz (here_all (¿(e.mono i)) ¿m)).fst

lemma near [Point] (a : Active W) (z : Hy (V 4)) (m : Ev (sp z ∈ K)) :
    Reduced.NearGood (v.uncurry z) :=
  let ⟨y,s,g,t⟩ := h.good a z m
  ⟨y,g,(NearStd.iff_dist s).mpr t⟩

lemma met {z : Var (V 4)} (cz : Comp H W z) (ok : Here W (sp z ∈ K)) :
    Comp H W (Ha.met v z) :=
  Reduced.comp_decode (h.jets cz ok).fst.fst fun a => h.near a _ (ok.ev a)

lemma test [StageTheory] {s : Var Ha.Scene} (e : Here W (receiver s ⊆ {z | sp z ∈ K}))
    (r : ReadyBoard .high W s) {z : Var (V 4)} (cz : Comp H W z)
    (ok : Here W (sp z ∈ K)) :
    Comp H W ((s.F v).uncurry z) := by
  have env := r.env (h.feed s e (z 0)) z cz (fun _ => by simp only [Lim, sub_self]; ugrow [])
  have j : Comp H W (v.j2.uncurry z) := by simpa only [uncurry_j2] using h.jets cz ok
  exact Reduced.comp_resid (env.pair j) (fun a => h.near a _ (ok.ev a))

end Pane
end

lemma good_margin {C : Hy ℝ} (s : Std YY C) {u : Hy (Ten ℝ)}
    (m : Ev (u ∈ margin Reduced.Good C)) : Warm Reduced.Good u :=
  (Warm.of_compact (s.map (margin Reduced.Good))
    (.of_forall (fun [_] => compact_margin ..)) m).mono
    (.of_forall (fun _ h => margin_safe h))

/-! ## The two fields in I -/

section
variable {θ : Turf} {p : Press θ}

def Trial.frame (x : Trial p) (w : Call) (l : Pulse) (d : Dial θ) : Bool → Orbit θ
  | false => x.orb w
  | true => x.perturbed w l d

def GoodFrame (o : Orbit θ) (C : ℝ) : Prop :=
  strings (bar θ 790) univ o.strand (C+C) ∧ Per o.u univ

lemma Trial.Prior.frame [Cusp.Engine] {x : Trial p} {C r} (h : x.Prior C r)
    (w : Call) (l : Pulse) (d : Dial θ) (m : Bool) :
    GoodFrame (x.frame w l d m) C := by
  obtain ⟨a,b⟩ := h.bound.2
  have n := strings_valid.nonneg a
  cases m with
  | false => exact ⟨strings_valid.mono a (le_add_of_nonneg_right n), h.tiled.base.u⟩
  | true =>
    refine ⟨strings_valid.add a (strings_valid.mono (strings_valid.smul d.probe b)
      (mul_le_of_le_one_left n ?_)), fun t ht => (h.tiled.base.u t ht).add
        ((h.tiled.kick.u t ht).map (d.probe • ·))⟩
    rw [abs_of_pos (d.pos _)]
    simpa [Dial.probe,Dial.fee] using d.anti (by norm_num : (0:ℝ) ≤ 100)
end

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W U : Work} (b : Bus W) (m : Bool)

def o : Vars (Orbit turf) := b.a.frame b.w b.l dial m
def f : Vars (Orbit turf) := b.x.frame b.w b.l dial m

lemma good_o : Here W (GoodFrame (b.o m) b.C) :=
  here_all (¿b.ready).canon.frame ..

lemma good_f : Here W (GoodFrame (b.f m) b.C) :=
  here_all (¿b.ready).raw.frame ..

lemma guarded : Here W (Guard b.w (b.o m) b.C press) := by
  cases m with
  | false => exact here_all (¿b.safe).orb
  | true => exact here_all (¿b.safe).plus

lemma match_taps : Here W (∀ t, ∀ y ∈ Ha.ki,
    tap t y (b.f m).strand = tap t y (b.o m).strand) := by
  cases m with
  | false => exact here_all fun t y hy => ((¿b.ready).base t y hy).symm
  | true =>
    simp only [f,o,Trial.frame,Trial.perturbed,map_add,map_smul]
    exact here_all fun t y hy =>
      congrArg₂ (fun x z => x + Dial.probe dial • z)
        ((¿b.ready).base t y hy).symm ((¿b.ready).kick t y hy).symm

lemma raw_tap {t : Var ℝ} {y : Var (V 3)} (ct : Comp H W t) (cy : Comp H W y) :
    Comp H W (tap t y (b.f m).strand) := by
  have c := b.access.west .rfl t y ct cy
  cases m with
  | false => exact c.fst
  | true =>
    simp only [f,Trial.frame,Trial.perturbed,map_add,map_smul]
    exact c.fst.add (Comp.smul Checker.dial.probe c.snd)

lemma read_tap {t : Var ℝ} {y : Var (V 3)} (ct : Comp H W t) (cy : Comp H W y)
    (ok : Here W (y ∈ Ha.ki)) :
    Comp H W (tap t y (b.o m).strand) :=
  (b.raw_tap m ct cy).congr (here_all (¿(b.match_taps m)) t y ¿ok)

lemma std2C : Std YY (b.C + b.C) := b.stdC.map fun c => c + c

lemma pane_I : Pane W Ha.ki (b.f m).u (b.o m).u where
  raw := inBox b.std2C (here_all (¿(b.good_f m)).1.1.1)
  canon := inBox b.std2C (here_all (¿(b.good_o m)).1.1.1)
  same := here_all fun _ hz => congrArg Prod.fst ((¿(b.match_taps m)) _ _ hz)
  ud := .of_forall Ha.uniqueDiffOn_ki
  eval _ e _ cz := ((b.mono e).raw_tap m (cz.app 0) (space cz)).fst
  good a _ hz := good_margin b.stdC (filter_all _ =>
    (¡((b.guarded m).ev a)).good _ _ ¡hz)

lemma pane_E : Pane W (Ha.ke S.cap) b.x.v b.a.v where
  raw := inBox b.stdC (here_all (¿b.ready).raw.bound.1.2)
  canon := inBox b.stdC (here_all (¿b.ready).canon.bound.1.2)
  same := here_all fun _ hz => ((¿b.ready).v _ hz).symm
  ud := b.booth.mono fun h => Ha.uniqueDiffOn_ke (by rw [h.cap]; norm_num)
  eval _ e _ cz := b.access.v e _ _ (cz.app 0) (space cz)
  good a _ hz := good_margin b.stdC (filter_all _ => (¡(b.safe.ev a)).east _ _ ¡hz)

/-! ## Sensors -/

include b in
lemma e_I : Here W (receiver S.setup.shrink ⊆ {z | sp z ∈ Ha.ki}) := here_all by
  have q := (¡b.booth).live
  change S.setup.shrink.sensors ⊆ _
  rw [Ha.Setup.shrink_sensors]
  exact fun _ hz =>
    lt_of_lt_of_le (q.studio.setup.supp (.inl hz)) (by norm_num : (0.120:ℝ) ≤ 0.133)
    |>.le

lemma e_E : Here W (receiver b.scene ⊆ {z | sp z ∈ Ha.ke S.cap}) := here_all by
  have q := ¡b.booth
  change b.scene.sensors ⊆ _
  rw [scene, Ha.Setup.expand_sensors, q.cap]
  intro z hz
  have t := q.east.setup.supp (.inl hz)
  exact ⟨(by norm_num : (0.123:ℝ) ≤ 0.138).trans t.1.le, t.2.le.trans (by norm_num)⟩

section
variable [StageTheory]

include b in
lemma stage_I : ReadyBoard .high W S.setup.shrink :=
  ready_shrink (b.std (fun _ s => s.setup)) (b.std (fun _ s => s.P))
    (b.booth.mono fun h => h.live.studio.setup.smooth)
    (b.booth.mono fun h => h.live.studio.setup.timed)
    (b.booth.mono fun h => h.live.studio.setup.periodic)
    b.west

lemma stage_E : ReadyBoard .high W b.scene :=
  ready_expand (b.std (fun _ s => s.east)) (b.std (fun _ s => s.P))
    (b.booth.mono fun h => h.east.setup.smooth)
    (b.booth.mono fun h => h.east.setup.timed)
    (b.booth.mono fun h => h.east.setup.periodic)
    b.east b.valid (fun n j _ => b.slots n j)

variable {t : Var ℝ} {y : Var (V 3)}

lemma reduce_E (ct : Comp H W t) (cy : Comp H W y) (ok : Here W (y ∈ Ha.ke S.cap)) :
    Comp H W (b.scene.F b.a.v t y) := by
  simpa only [uncurry_tx] using
    b.pane_E.test b.e_E b.stage_E (coords4 ct cy) (by simpa only [sp_tx] using ok)

lemma reduce_I (ct : Comp H W t) (cy : Comp H W y) (ok : Here W (y ∈ Ha.ki)) :
    Comp H W (S.scene.F (b.o m).u t y) := by
  refine ((b.pane_I m).test b.e_I b.stage_I (coords4 ct cy)
    (by simpa only [sp_tx] using ok)).congr ?_
  exact here_all by beta_reduce; rw [uncurry_tx, ← (¡b.booth).live.shrink]

lemma output (n : Hy ℤ) (sn : Std YY n) (i : Hy ℕ) :
    Comp H W (b.scene.output b.a.v n i) :=
  b.stage_E.output (b.pane_E.feed b.scene b.e_E (n * b.scene.setup.span)) n
    (.int_std (sn.mono YY_le_TicketLvl))
    (fun _ => by simp only [Lim,sub_self]; ugrow []) i
end

/-! ## Slot access -/

lemma slot {t : Var ℝ} (ct : Comp H W t) : Comp H W ((b.o m).q t) :=
  (b.read_tap m ct .zero (here_all origin)).snd.fst

lemma deriv_slot {t : Var ℝ} (ct : Comp H W t) :
    Comp H W (deriv (b.o m).q t) := by
  simp only [← iteratedDeriv_one]
  refine Comp.iteratedDeriv_gap _ (.const _) (.const 1)
    ⟨1,.const _,.of_forall le_rfl⟩ ?_
    (fun _ cy _ => b.slot m (ct.add cy))
  intro _ a y _ _
  have e : Ev (ContDiffAt ℝ (↑(1+1 : ℕ)) (b.o m).q (t+y) ∧
      ‖iteratedDeriv (1+1) (b.o m).q (t+y)‖ ≤ b.C+b.C) :=
    filter_all _ => by
      obtain ⟨c,d⟩ := cube_at (j := 1+1) (¡((b.good_o m).ev a)).1.1.2
        (by upar at (¡turf_valid).tower) (t+y)
      exact ⟨c,norm_iteratedFDeriv_eq_norm_iteratedDeriv.ge.trans
        ((iteratedFDeriv_le_jnorm le_rfl).trans d)⟩
  refine ⟨e.mono And.left, ?_⟩
  ugrow [e.mono And.right,b.std2C.level_bound,scale .high]

end Bus

/-! ## Detuning -/

section
open Micro

structure Disc (u : Field) (C : ℝ) : Prop where
  iso : Iso 5 univ u C
  per : Per u univ

lemma GoodFrame.disc {θ : Turf} {o : Orbit θ} {C} (h : GoodFrame o C) (v : θ.Valid) :
    Disc o.u (C+C) :=
  ⟨Iso_of_le h.1.1.1 (by upar at v.tower), h.2⟩

namespace Disc
variable {u : Field} {C : ℝ} (h : Disc u C) (t : ℝ)

include h

lemma cd : u.Class 1 univ :=
  Iso_class (Iso_of_le h.iso (by decide)) isOpen_univ

lemma line (x) : Gauge.ofNorm.cube 3 univ (fun t => u t x) C :=
  Gauge.cube_apply (Gauge.cube_flip (Iso_rg (k' := 0) h.iso (by decide))) (mem_univ x)

lemma space : Gauge.ofNorm.cube 4 univ (u t) C :=
  Gauge.cube_apply (Iso_rg (j := 0) h.iso (by decide)) (mem_univ t)

lemma velocity : Gauge.ofNorm.cube 4 univ (u.dt t) C :=
  Gauge.cube_apply (Iso_rg (j := 0) (Iso_derivSlice h.iso h.cd .univ 0)
    (by decide)) (mem_univ t)

lemma tiled : TPer (u t) := h.per t (mem_univ t)
lemma tiled_dt : TPer (u.dt t) := h.per.dt h.cd .univ t (mem_univ t)

lemma position : ContDiff ℝ 1 (u t) :=
  (contDiffOn_univ.mp (cube_contDiffOn (h.space t) isOpen_univ)).of_le (by decide)

lemma smooth_dt : Continuous (u.dt t) :=
  (contDiffOn_univ.mp (cube_contDiffOn (h.velocity t) isOpen_univ)).continuous

end Disc

lemma Booth.damp_eq [Cusp.Engine] [He.DampAPI] {θ : Turf} {s : Console θ}
    (b : Booth s) {u v : Field} {C} (hu : Disc u C) (hv : Disc v C)
    (e : ∀ t, EqOn (u t) (v t) Ha.ki) (k : ℝ) :
    s.damp.op k u = s.damp.op k v := by
  have d := b.live.studio.damp
  have pos := one_pos.trans_le b.live.one
  have eq (t) : EqOn (u t) (v t) (Function.support s.damp.pad) := by
    intro x hx
    obtain ⟨i,h⟩ := Ha.exists_grid_cube x
    rw [← hu.tiled t x i, ← hv.tiled t x i]
    have a : x + grid i ∈ tsupport s.damp.pad :=
      subset_tsupport _ (show s.damp.pad _ ≠ 0 by rw [d.pc]; exact hx)
    have y : rad _ < 0.120 := b.live.studio.pad ⟨a,h⟩
    exact e t (y.le.trans (by norm_num : (0.120:ℝ) ≤ 0.133))
  funext t
  have est := d.est pos (E := Ten ℝ) (S := s.damp.step) s.damp.real
  have g := est.congr k (hu.tiled t) (hu.tiled_dt t)
    (hu.position t) (hu.smooth_dt t) (hv.tiled t) (hv.tiled_dt t) (hv.position t)
    (hv.smooth_dt t) (eq t)
    (fun _ hx => congrArg (fun f : ℝ → Ten ℝ => deriv f t) (funext fun t => eq t hx))
  exact congrArg (s.damp.pulse t • ·) g
end

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W U : Work} (b : Bus W)

abbrev k : Var ℝ := (press.feed Studio.issue b.q).k

lemma freq_one : Here W (1 ≤ b.k) := Here.of fun a => by
  have e : Ev (b.q.h ≤ 1) := by ugrow [(b.req.tiny a).h]
  exact filter_all _ =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ¡(b.req.positive a) ¡e
      (by norm_num [bStar])

section
open He He.Damp

include b in
lemma armed : Armed H W S.damp S.P where
  sd := (b.std (fun _ s => s.damp)).mono YY_le_TicketLvl
  sp := (b.std (fun _ s => s.P)).mono YY_le_TicketLvl
  simple := b.booth.mono fun h => h.simple
  good := b.booth.mono fun h => h.live.studio.damp
  ne := b.booth.mono fun h => (one_pos.trans_le h.live.one).ne'
  comp := b.period

variable (m : Bool) {t : Var ℝ} {x : Var (V 3)}

lemma disc_f : Here W (Disc (b.f m).u (b.C+b.C)) :=
  here_all (¿(b.good_f m)).disc ¡turf_valid

lemma seen (ct : Comp H W t) : Seen H W 3 ((b.f m).u t) where
  jet a x :=
    .of_bound (b.std2C.level_bound.mono (scale _))
      (filter_all _ => cube_at ((¡((b.disc_f m).ev a)).space t) (by decide) x)
  eval _ i _ cx := ((b.mono i).raw_tap m (ct.mono i) cx).fst

lemma dt (ct : Comp H W t) (cx : Comp H W x) : Comp H W ((b.f m).u.dt t x) :=
  Comp.deriv (fun s => (b.f m).u s x)
    (fun a _ _ => .of_bound (b.std2C.level_bound.mono (scale _))
      (filter_all _ => cube_at ((¡((b.disc_f m).ev a)).line x) (by decide) _))
    (fun _ cy _ => (b.raw_tap m (ct.add cy) cx).fst)

lemma seen_dt (ct : Comp H W t) : Seen H W 3 ((b.f m).u.dt t) where
  jet a x :=
    .of_bound (b.std2C.level_bound.mono (scale _))
      (filter_all _ => cube_at ((¡((b.disc_f m).ev a)).velocity t) (by decide) x)
  eval _ i _ cx := (b.mono i).dt m (ct.mono i) cx

lemma damp_raw (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W (S.damp.op b.k (b.f m).u t x) :=
  (b.armed.pulse ct).smul <| b.armed.step (b.seen m ct) (b.seen_dt m ct)
    (here_all (¿(b.disc_f m)).tiled _) (here_all (¿(b.disc_f m)).tiled_dt _)
    (freq b.req _) b.freq_one cx

lemma damp [DampAPI] (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W (S.damp.op b.k (b.o m).u t x) :=
  (b.damp_raw m ct cx).congr (here_all congrFun (congrFun
    ((¡b.booth).damp_eq ¿(b.disc_f m) ((¿(b.good_o m)).disc ¡turf_valid)
      (fun t _ h => congrArg Prod.fst ((¿(b.match_taps m)) t _ h)) b.k) t) x)

end

/-! ## Forcing -/

section
variable {t : Var ℝ} {x : Var (V 3)}

lemma kick (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W ((b.a.drive b.w b.l).force t x) := by
  rcases b.pulse with ⟨_,_,_,h⟩ | ⟨full,f,R,s,h⟩
  · exact Comp.zero.congr (here_all
      congrArg (fun l => (b.a.drive b.w l).force t x) (¡h).1.symm)
  suffices c : Comp H W (f t x) from
    c.congr (here_all congrArg (fun l => (b.a.drive b.w l).force t x) (¡h).1.symm)
  refine (ct.pair cx).follow_map full (fun z => f z.1 z.2) ?_ ?_
  · intro _ _
    have e : Ev (‖f t x‖ ≤ R) := filter_all _ => Iso_eval (¡h).2.2.1 (mem_univ _) x
    change ‖f t x‖ ≲[(H).poly] 1
    ugrow [e,s.level_bound,scale .high]
  · intro _ _ y hy
    have e : Ev (‖f t x - f y.1 y.2‖ ≤ R * ‖(t,x) - y‖) :=
      filter_all _ => iso_lip (by upar at (¡turf_valid).tower) (¡h).2.2.1 (t,x) y
    change ‖f t x - f y.1 y.2‖ ≺[(H).poly] 1
    ugrow [e,s.level_bound,scale .high,hy]

lemma force (m : Bool) (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W ((b.o m).force t x) := by
  cases m with
  | false => exact .zero
  | true =>
    change Comp H W (0 + Dial.probe dial • (b.a.drive b.w b.l).force t x)
    exact Comp.zero.add (dial.probe.smul (b.kick ct cx))

lemma wave [StageTheory] [He.DampAPI] (m : Bool) (ct : Comp H W t) (cx : Comp H W x)
    (ok : Here W (x ∈ Ha.ki)) :
    Comp H W ((signal press b.w (b.o m)).u t x) :=
  ((b.reduce_I m ct cx ok).add (b.damp m ct cx)).sub (b.force m ct cx)
end

end Bus

/-! ## Across the rim -/

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W U : Work} (b : Bus W)

open World
open scoped Matrix

section
variable [Ha.SwitchPlay] {z : Var (V 4)}

lemma switched (cz : Comp H W z) (ok : Here W (sp z ∈ Ha.ke 0.133)) :
    Comp H W (Ha.switched b.a.base.u z) := by
  have w := Ha.SwitchPlay.eval cz (here_all
    ⟨(by norm_num : (0.05:ℝ) ≤ 0.123).trans (¿ok).1, (¿ok).2.trans (by norm_num)⟩)
  have v : Comp H W (switch z) := w.fst.fst
  have c : Comp H W (radClock (sp z)) :=
    ((v.app 0).add (cz.app 0)).congr (here_all by
      beta_reduce; rw [switch_time,sub_add_cancel])
  have j : Comp H W (jacmat switch z) :=
    .matrix_fixed fun j i => (w.fst.snd.app i).app j
  have k : Comp H W (jacmat switch z)ᵀ :=
    .matrix_fixed fun i j => (w.fst.snd.app i).app j
  have m := (b.pane_I false).met v (here_all
    show sp (switch z) ∈ Ha.ki from (sp_switch z).symm ▸ (show sp z ∈ Ha.ki from (¿ok).2))
  refine (Comp.exp (Comp.ofNat.neg.mul c) ?_).smul ((k.mat_mul m).mat_mul j)
  intro _ a
  obtain ⟨B,h⟩ := ((Ha.isCompact_ke 0.133).image
    ((continuous_const (y := -2)).mul continuous_radClock).rexp).bddAbove
  have e : Ev (|Real.exp (-2 * radClock (sp z))| ≤ B) :=
    (ok.ev a).mono fun hx => (abs_of_pos (Real.exp_pos _)).le.trans
      (h (mem_image_of_mem _ hx))
  ugrow [e]

lemma encode (cz : Comp H W z) (ok : Here W (sp z ∈ Ha.ke 0.133)) :
    Comp H W (Reduced.encode (Ha.switched b.a.base.u z)) := by
  apply Reduced.comp_encode_sep (b.switched cz ok)
  intro _ a
  have p := (b.safe.ev a).mono fun h => h.pos
  have e : Ev (b.C⁻¹ ≤ Ha.switched b.a.base.u z 1 1) :=
    filter_all _ => (¡(b.safe.ev a)).switch _ ¡(ok.ev a)
  ugrow [p,e,b.stdC.level_bound,scale .high]

lemma rim {p : Var Point4} (cp : Comp H W p) (ok : Here W (p.2 ∈ Ha.ke 0.133)) :
    Comp H W (b.a.height b.w b.l dial .rim p) := by
  have z := coords4 cp.fst cp.snd
  have w : Here W (sp (tx p.1 p.2) ∈ Ha.ke 0.133) := by simpa only [sp_tx]
  have e : Here W (sp (tx p.1 p.2) ∈ Ha.ke S.cap) := here_all
    ⟨(¿w).1,(¿w).2.trans ((by norm_num : (0.133:ℝ) ≤ 0.196).trans (¡b.booth).cap.ge)⟩
  have c : Comp H W (b.a.v.uncurry (tx p.1 p.2)) := (b.pane_E.jets z e).fst.fst
  simp only [uncurry_tx] at c
  exact (c.sub (b.encode z w)).norm

end
end Bus

/-! ## Peak search on a box -/

namespace Peak
open Real

def inner : Check → ℚ
 | .both => 0
 | _ => 0.123

def outer : Check → ℚ
 | .east => 0.196
 | _ => 0.133

def polar (x : V 3) : V 3 :=
  ![x 0 * cos (x 1), x 0 * sin (x 1) * cos (x 2), x 0 * sin (x 1) * sin (x 2)]

def point (z : V 4) : Point4 := (z 0, polar (sp z))

lemma radius (x : V 3) (h : 0 ≤ x 0) : rad (polar x) = x 0 := by
  apply (sq_eq_sq₀ (rad_nonneg _) h).mp
  rw [rad_sq, dotProduct, Fin.sum_univ_three]
  simp [polar]
  linear_combination x 0 ^ 2 * sin_sq_add_cos_sq (x 1) +
    (x 0 * sin (x 1)) ^ 2 * sin_sq_add_cos_sq (x 2)

lemma angles (x : V 3) : ∃ a ∈ Icc (-π) π, ∃ b ∈ Icc (-π) π,
    polar ![rad x,a,b] = x := by
  let w : ℂ := ⟨x 1,x 2⟩
  let z : ℂ := ⟨x 0,‖w‖⟩
  have e : rad x = ‖z‖ := by
    apply (sq_eq_sq₀ (rad_nonneg _) (norm_nonneg _)).mp
    rw [rad_sq, dotProduct, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk, ← sq ‖w‖, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, add_assoc]
  rw [e]
  refine ⟨_, abs_le.mp z.abs_arg_le_pi, _, abs_le.mp w.abs_arg_le_pi, ?_⟩
  have r : ‖z‖ * sin z.arg = ‖w‖ := z.norm_mul_sin_arg
  funext i
  fin_cases i
  · exact z.norm_mul_cos_arg
  · exact (congrArg (· * cos w.arg) r).trans w.norm_mul_cos_arg
  · exact (congrArg (· * sin w.arg) r).trans w.norm_mul_sin_arg

variable {θ : Turf} {p : Press θ} (c : Check)

lemma gap : (0:ℝ) ≤ inner c ∧ (inner c : ℝ) ≤ outer c ∧ (outer c : ℝ) ≤ 1 := by
  cases c <;> norm_num [inner,outer]

lemma region (hc : p.base.cap = 0.196) (x : V 3) :
    x ∈ c.region p ↔ rad x ∈ Icc (inner c : ℝ) (outer c) := by
  cases c <;> simp [Check.region, hc, Ha.ki, Ha.ke, inner,outer,rad_nonneg]

def start : V 3 := ![(inner c : ℝ), -π,-π]
def stop : V 3 := ![(outer c : ℝ), π,π]

variable (d : Dial θ)

def left : V 4 := tx (-(2*d.n)) (start c)
def right : V 4 := tx (2*d.n) (stop c)

abbrev box : Set (V 4) := Icc (left c d) (right c d)

lemma left_le : left c d ≤ right c d := by
  intro i
  fin_cases i
  · exact neg_le_self (by positivity : (0:ℝ) ≤ 2*d.n)
  · exact (gap c).2.1
  · exact neg_le_self pi_pos.le
  · exact neg_le_self pi_pos.le

lemma spatial {z} (h : z ∈ box c d) : sp z ∈ Icc (start c) (stop c) := by
  constructor
  · simpa only [left,sp_tx] using (show sp (left c d) ≤ sp z from fun i => h.1 _)
  · simpa only [right,sp_tx] using (show sp z ≤ sp (right c d) from fun i => h.2 _)

lemma space (hc : p.base.cap = 0.196) {z} (h : z ∈ box c d) : (point z).2 ∈ c.region p := by
  have t : sp z 0 ∈ Icc (inner c : ℝ) (outer c) :=
    ⟨(spatial c d h).1 0,(spatial c d h).2 0⟩
  change polar (sp z) ∈ _
  rwa [region c hc, radius _ ((gap c).1.trans t.1)]

lemma image_point (hc : p.base.cap = 0.196) :
    point '' box c d = d.window ×ˢ c.region p := by
  apply Subset.antisymm
  · rintro _ ⟨z,h,rfl⟩
    exact ⟨⟨h.1 0,h.2 0⟩, space c d hc h⟩
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨a,ha,b,hb,e⟩ := angles x
    have r := (region c hc x).mp hx
    refine ⟨tx t ![rad x,a,b], ⟨fun i => ?_,fun i => ?_⟩, ?_⟩
    · fin_cases i
      · exact ht.1
      · exact r.1
      · exact ha.1
      · exact hb.1
    · fin_cases i
      · exact ht.2
      · exact r.2
      · exact ha.2
      · exact hb.2
    · rw [point,tx_zero,sp_tx,e]

open scoped NNReal

lemma lip_polar :
    ∃ K, LipschitzOnWith K polar (Icc (start c) (stop c)) := by
  have f : ContDiff ℝ 1 polar := contDiff_pi.mpr fun i => by
    fin_cases i <;> simp [polar] <;> fun_prop
  exact f.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc

lemma lip_point {K : ℝ≥0} (g : LipschitzOnWith K polar (Icc (start c) (stop c))) :
    LipschitzOnWith (K+1) point (box c d) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Prod.dist_eq, NNReal.coe_add, NNReal.coe_one]
  refine max_le ?_ ((g.dist_le_mul _ (spatial c d hx) _ (spatial c d hy)).trans ?_)
  · rw [dist_eq_norm,dist_eq_norm]
    exact (norm_le_pi_norm (x-y) 0).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by simp))
  · rw [dist_eq_norm,dist_eq_norm,← sp_sub]
    exact mul_le_mul (by simp) (norm_sp_le _) (norm_nonneg _) (by positivity)

variable [Cusp.Engine]

lemma maximum (hc : p.base.cap = 0.196)
    {x : Trial p} {w : Call} {l : Pulse} {C : ℝ} (h : x.Smooth w l d C)
    {K} (g : LipschitzOnWith K polar (Icc (start c) (stop c))) :
    let f := fun z => x.height w l d c (point z)
    let P := x.peak w l d c
    (∀ z ∈ box c d, f z ≤ P) ∧ (∃ z ∈ box c d, f z = P) ∧
    LipschitzOnWith (C.toNNReal * (K+1)) f (box c d) := by
  intro f P
  have lip : LipschitzOnWith (C.toNNReal * (K+1)) f (box c d) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (h c _ _ (space c d hc hx) (space c d hc hy)).trans ?_
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul (le_coe_toNNReal _) ((lip_point c d g).dist_le_mul _ hx _ hy)
      dist_nonneg C.toNNReal.coe_nonneg
  obtain ⟨a,ma,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (left_le c d)) lip.continuousOn
  have i : P = f a := by
    unfold P; rw [Trial.peak, ← image_point c d hc, image_image]
    refine IsGreatest.csSup_eq ⟨⟨a,ma,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩; exact m hx
  rw [i]
  exact ⟨fun _ e => m e,⟨a,ma,rfl⟩,lip⟩

omit [Cusp.Engine]

variable [Session] {W : Work}

lemma comp_point {z : Var (V 4)} (cz : Comp H W z) :
    Comp H W (point z) := by
  have x := Checker.space cz
  refine (cz.app 0).pair (.pi_fixed fun i => ?_)
  fin_cases i
  · exact (x.app 0).mul (x.app 1).cos
  · exact ((x.app 0).mul (x.app 1).sin).mul (x.app 2).cos
  · exact ((x.app 0).mul (x.app 1).sin).mul (x.app 2).sin

lemma comp_left : Comp H W (left c dial) := by
  refine coords4 (Comp.ofNat.mul dial.comp).neg (.pi_fixed fun i => ?_)
  fin_cases i
  · exact .rat (inner c)
  · exact Comp.real_pi.neg
  · exact Comp.real_pi.neg

lemma comp_right : Comp H W (right c dial) := by
  refine coords4 (Comp.ofNat.mul dial.comp) (.pi_fixed fun i => ?_)
  fin_cases i
  · exact .rat (outer c)
  · exact .real_pi
  · exact .real_pi
end Peak

lemma check_sup (f : Check → ℝ) :
    ⨆ c, f c = max (f .both) (max (f .east) (f .rim)) := by
  have b := (finite_range f).bddAbove
  refine le_antisymm (ciSup_le fun i => ?_) (max_le (le_ciSup b _)
    (max_le (le_ciSup b _) (le_ciSup b _)))
  cases i with
  | both => exact le_max_left ..
  | east => exact (le_max_left ..).trans (le_max_right ..)
  | rim => exact (le_max_right ..).trans (le_max_right ..)

section
variable [Session] {W : Work}

lemma array_norm {I : Hy Type} [∀ [UIdx], Fintype I]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E] [CompNorm E]
    {x : Vars (I → E)} (s : Std YY I) (c : Comp H W x) :
    Comp H W ‖x‖ := by
  let f (I : Type) (g : I → E) (i : Option I) := ‖i.elim 0 g‖
  have le (I : Type) [Fintype I] (g : I → E) (i) : f I g i ≤ ‖g‖ := by
    cases i with
    | none => simp [f]
    | some j => exact norm_le_pi_norm g j
  refine Comp.of_max_std Finset.univ ?_ (f I x)
    (here_all fun i _ => le I x i) ?_ (fun i _ => (c.app_option i .zero).norm)
  · simpa [Nat.card_eq_fintype_card] using
      (s.mono YY_le_TicketLvl).map (fun I => Nat.card (Option I))
  · exact here_all by
      obtain ⟨i,m⟩ := Finite.exists_max (f I x)
      exact ⟨i,Finset.mem_univ _, (le I x i).antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => m (some j))⟩

lemma slots_norm {q : Vars (Slot turf)} (c : Comp H W q) :
    Comp H W ‖q‖ :=
  (array_norm (turfYY.map (fun θ => Frame.Mode θ.a)) c.fst).max
    (c.snd.fst.norm.max (array_norm (turfYY.map Cusp.CorrKey) c.snd.snd))

lemma tap_norm {x : Vars (Sample turf)} (c : Comp H W x) :
    Comp H W ‖x‖ :=
  c.fst.norm.max ((slots_norm c.snd.fst).max c.snd.snd.norm)
end

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W U : Work} (b : Bus W)

def tip (m : Bool) : Vars (Cusp.Input turf) := (rig press b.w (b.o m)).tip

/-- Feasible readings needed from the cusp player. -/
def Plays : Prop :=
  ∀ (m : Bool) (t : Var ℝ) (x : Var (V 3)), Comp H W t → Comp H W x →
  Comp H W ((b.tip m).err t) ∧
  Comp H W ((b.tip m).play S.cut S.P (b.o m).tape t x)

/-- Feasible meter errors. -/
def Measures : Prop := Comp H W (b.a.errors b.w b.η)

variable [StageTheory] [He.DampAPI]

lemma test (h : b.Plays) (m : Bool) {t : Var ℝ} {y : Var (V 3)}
    (ct : Comp H W t) (cy : Comp H W y) (ok : Here W (y ∈ Ha.ki)) :
    Comp H W (tap t y (signal press b.w (b.o m))) := by
  have r := b.read_tap m ct cy ok
  obtain ⟨e,p⟩ := h m t y ct cy
  exact (b.wave m ct cy ok).pair (e.pair ((r.fst.sub p).sub r.snd.snd))

variable [Ha.SwitchPlay]

lemma height (h : b.Plays) (c : Check)
    {p : Var Point4} (cp : Comp H W p) (ok : Here W (p.2 ∈ c.region press)) :
    Comp H W (b.a.height b.w b.l dial c p) := by
  cases c with
  | both =>
    exact (tap_norm (b.test h false cp.fst cp.snd ok)).max
      (tap_norm (b.test h true cp.fst cp.snd ok))
  | east => exact (b.reduce_E cp.fst cp.snd ok).norm
  | rim => exact b.rim cp ok

open Peak
open scoped NNReal
variable (h : ∀ (U : Work) (t : Bus U), t.Plays)
include h

lemma peak (c : Check) :
    Comp H W (b.a.peak b.w b.l dial c) := by
  let f : Var (V 4 → ℝ) := fun z => b.a.height b.w b.l dial c (point z)
  let P : Var ℝ := b.a.peak b.w b.l dial c
  obtain ⟨K,g⟩ := lip_polar c
  let k : Hy ℝ≥0 := b.C.toNNReal * (K+1)
  have q : Here W ((∀ z ∈ box c dial, f z ≤ P) ∧
      (∃ z ∈ box c dial, f z = P) ∧ LipschitzOnWith k f (box c dial)) :=
    here_all maximum c dial (¡b.booth).cap (¿b.ready).smooth g
  refine Comp.of_max_box (comp_left c) (comp_right c) f (here_all (¿q).1)
    (here_all (¿q).2.1) ?_ ?_
  · intro _ a
    exact StableOn.lipschitz ((q.ev a).mono fun q => q.2.2)
      (((b.stdC.map fun x => x.toNNReal * (K+1)).map NNReal.toReal).level_bound.mono (scale _))
  · intro U i z cz hz
    exact (b.mono i).height (h U _) c (comp_point cz)
      (here_all Peak.space c dial (¡b.booth).cap ¿hz)

lemma score (g : b.Measures) : Comp H W b.due := by
  simp only [due, Trial.score, check_sup]
  unfold Measures at g
  have e : Comp H W ‖b.a.errors b.w b.η‖ :=
    (array_norm (b.std fun _ s => ↥(s.cmd.job.c.nodes)) g.fst).max
      (array_norm (b.std fun _ s => ↥(s.board)) g.snd)
  exact e.max (dial.weight.mul
    ((b.peak h .both).max ((b.peak h .east).max (b.peak h .rim))))

end Bus

open Weyl

lemma rat {P : Plan} {W : Work} {x : Hy ℝ} (s : Std P.stage x)
    (h : Ev (∃ q : ℚ, (x : ℝ) = q)) : Comp P W x := by
  obtain ⟨q,c,e⟩ := (s.map (fun x (q : ℚ) => x = q)).ev_exists.mp h
  exact (Comp.rat_std c).congr (here_all (¡e).symm)

/-! ## Lens -/

lemma x0 {P : Plan} {W : Work} {k : Hy ℕ} {s : Vars (Frame.Slot k)}
    (c : Comp P W s) : Comp P W (s.X 0) := by
  simp only [Frame.Slot.X_zero]
  refine .pi_fixed ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [tx_zero]
    refine (c.app (.ang ⟨0,by simp⟩)).congr (here_all ?_)
    beta_reduce
    rw [← Frame.Slot.coeff_P s]
    simp
  | succ i => simpa only [tx_succ, Frame.Slot.B] using c.app (.move i)

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W : Work} (b : Bus W) (m : Bool) {t : Var ℝ}
open Cusp
open scoped Cusp.Fast

lemma head (ct : Comp H W t) : Comp H W ((b.tip m).tip t) :=
  coords4 ct (x0 (b.slot m ct).fst)

lemma heart : Here W (sp ((b.tip m).tip t) ∈ Ha.ki) := here_all (¿(b.guarded m)).tip t

lemma local_box (b : Bus W) : InBox W S.setup.localS.uncurry := by
  obtain ⟨c,s,h⟩ := (b.std (fun θ s c => Iso (bar θ 790) univ s.setup.localS c)).ev_exists.mp
    (b.booth.mono fun h =>
      (h.live.studio.setup.smooth.localS.of_le le_top).iso h.live.periodic.s
        (one_pos.trans_le h.live.one))
  exact inBox s (here_all ¡h)

lemma jar (ct : Comp H W t) :
    Comp H W (SmoothBranching.jar (depth turf) (b.tip m).g ((b.tip m).tip t)) := by
  let I (θ : Turf) := ↥(Taylor.through (Fin 4) (depth θ))
  have : ∀ [UIdx], Nonempty (I turf) := fun [_] => ⟨0,by simp⟩
  refine Comp.pi (ι := I turf) ?_
  intro l
  have p := b.pane_I m
  refine paid_pds (u := fun x => (S.setup.localS.uncurry x, (b.f m).u.uncurry x))
    (v := (b.tip m).g)
    (fun a x => (b.local_box a x).prodMk (p.raw a x))
    (fun a x => (b.local_box a x).prodMk (p.canon a x))
    (fun z cz => (b.west.localS .rfl _ (cz.app 0) _ (space cz)).pair (p.eval .rfl z cz))
    p.ud (here_all fun _ hz => Prod.ext rfl ((¿p.same) hz)) (b.head m ct) (b.heart m)
    ?_ ?_
  · exact (turfYY.map (fun θ => Set.range fun i : I θ => i.1.toList)).of_mem_finite
      (.of_forall (fun [_] => finite_range _)) (.of_forall (mem_range_self _))
  · exact turf_valid.mono fun h => by
      rw [Multiset.length_toList]
      exact (Nat.mul_le_mul_left 2 (Taylor.mem_through.mp l.prop)).trans (by unfold depth Cusp.N; upar at h.tower)

lemma freq_tip : Comp H W (b.tip m).r := by
  cases m with
  | false => exact b.rates
  | true =>
    exact b.rates.congr (here_all by
      have h : (b.a.drive b.w b.l).rates = 0 := by
        unfold Trial.drive
        cases b.l <;> rfl
      change _ = _ + Dial.probe dial • (b.a.drive b.w b.l).rates
      rw [h, smul_zero, add_zero]
      rfl)

abbrev focus (t : Var ℝ) : Vars (Readout turf) :=
  (b.tip m).lens (depth turf) t

lemma lens (ct : Comp H W t) : Comp H W (b.focus m t) :=
  (b.freq_tip m).pair ((b.slot m ct).pair (b.jar m ct))

lemma warm [Point] (a : Active W) :
    VWarm YY (fun l => l.view.Well S.cut) (b.focus m t) := by
  have s : VStdPred YY (fun l : Readout turf =>
      l ∈ margin (fun i => i.view.Well S.cut) b.C) :=
    (b.std fun θ s c =>
      vPTag (fun l : Readout θ => l ∈ margin (fun i : Readout θ => i.view.Well s.cut) c)).map₂ b.stdC
      (fun f c => f c)
  exact (VWarm.of_compact s (.of_forall (fun [_] => compact_margin ..))
    (((b.guarded m).ev a).mono fun h => h.lens t)).mono
    (.of_forall (fun z h => margin_safe (x := z) h))

lemma view (ct : Comp H W t) : Comp H W ((b.tip m).view t) :=
  (b.freq_tip m).pair ((b.slot m ct).pair
    ((b.pane_I m).jets (b.head m ct) (b.heart m)).fst.fst)

lemma view_warm [Point] (a : Active W) :
    VWarm YY (fun w => w.Well S.cut) ((b.tip m).view t) := by
  have s : VStdFun YY (Lens.view (θ := turf) (n := depth turf)) :=
    turfYY.map fun θ => vFTag (Lens.view (θ := θ) (n := depth θ))
  simpa only [focus, Input.view_lens] using
    ((b.warm m (t := t) a).image (Q := fun w => w.Well S.cut) s
      (.of_forall (fun l h => ⟨h, Lens.viewL.continuous.continuousAt⟩)))

lemma err [LocatorAPI] [CookExec] (ct : Comp H W t) :
    Comp H W ((b.tip m).err t) := by
  simp only [Input.err,LocatorAPI.field]
  exact (b.deriv_slot m ct).sub (CookExec.field goodTurf (b.lens m ct)
    (fun a => (b.warm m a).mono (.of_forall (fun _ h => h.toFine))))

end Bus

/-! ## Access to pulsed tape

Read intermediate primitives via a bounded-depth Weyl action.
-/

namespace Lift
open Weyl.WOp

def back (θ : Turf) := Mono.long (-((θ.L - θ.L/2 : ℕ) : ℤ))

def lift (θ : Turf) (A : WOp (Fin 2) (Fin 2)) :=
  WOp.letter (Fin 2) (back θ) * A

lemma read {θ : Turf} (v : θ.Valid) {A : WOp (Fin 2) (Fin 2)} (h : A.depth ≤ θ.B)
    {p : Page} (m : Mom θ.B p) :
    (lift θ A).depth ≤ θ.L ∧
    (lift θ A).act (Dv θ.L p) = Dv (θ.L/2) (A.turn θ.L p) := by
  have d : (WOp.letter (Fin 2) (back θ)).depth + A.depth ≤ θ.L := by
    refine (Nat.add_le_add (depth_letter _) h).trans ?_
    simp only [back, Mono.depth_long, Int.natAbs_neg, Int.natAbs_natCast]
    upar at v.tower
  refine ⟨(depth_mul_le _ _).trans d, ?_⟩
  rw [lift, act_mul (Mom.mono ⟨p,rfl⟩ d), act_letter, back, Mono.act_long_neg,
    ← Dv_turn A θ.L (m.mono h)]
  have e := Dv_add (θ.L - θ.L/2) (θ.L/2) (A.turn θ.L p)
  rw [Nat.sub_add_cancel (Nat.div_le_self _ _)] at e
  rw [e, primitive_Dv]

lemma coeff [Session] {W : Work} {m : Hy Mono} (hm : Ev (m.depth ≤ turf.B))
    {A : Hy (Mat 2 2)} (c : Comp H W A) (n : Hy Mono) :
    Comp H W ((lift turf (single m A)).coeff n) := by
  have s : Std YY m :=
    (turfYY.map fun t => (Mono.box t.B : Set Mono)).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) (hm.mono fun h => Mono.mem_box.mpr h)
  simp only [lift, WOp.letter, coeff_single_mul_single, Matrix.one_mul]
  refine Comp.smul (rat ?_ ?_) c
  · exact (finite_app (turfYY.map₂ s fun t x y => (back t).prod x y)
      (.of_forall (Finsupp.finite_range _)) n).mono YY_le_TicketLvl
  · exact .of_forall (fun [_] =>
      let ⟨z,h⟩ := (back turf).prod_integer m n
      ⟨z,by simpa using h⟩)

end Lift

lemma bit {P : Plan} {W : Work} {x : Hy ℝ} (e : Ev (x = 1 ∨ x = 0)) :
    Comp P W x := by
  rcases ev_or.mp e with h|h
  · exact Comp.one.congr (here_all (¡h).symm)
  · exact Comp.zero.congr (here_all (¡h).symm)

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W : Work} (b : Bus W)

abbrev reel : Var Page := b.a.tape b.w

lemma size [Point] (a : Active W) :
    size (4 * turf.L + 10) b.reel ≲[(H).poly] 1 := by
  have e : Ev (Weyl.size (4 * turf.L + 10) b.reel ≤ b.C) := filter_all _ => by
    refine (size_mono (show 4 * turf.L + 10 ≤ turf.S ^ 4 by upar at (¡turf_valid).tower)
      b.reel).trans ?_
    have h := ((¡(b.safe.ev a)).orb.tape 0).2
    rw [zero_mul,Real.exp_zero,mul_one] at h
    exact h
  have f : Ev (0 ≤ Weyl.size (4 * turf.L + 10) b.reel) := .of_forall (apply_nonneg ..)
  ugrow [f,e,b.stdC.level_bound,scale .high]

open Weyl.WOp
variable [Cusp.ActExec] {x : Var (V 3)}

lemma turned {m : Hy Mono} (hm : Ev (m.depth ≤ turf.B))
    {A : Hy (Mat 2 2)} (c : Comp H W A) (cx : Comp H W x) :
    Comp H W (Dv (turf.L/2) ((single m A).turn turf.L b.reel) x) := by
  let op : Var (WOp (Fin 2) (Fin 2)) := Lift.lift turf (single m A)
  have r : Here W (op.depth ≤ turf.L ∧
      op.act (Dv turf.L b.reel) = Dv (turf.L/2) ((single m A).turn turf.L b.reel)) :=
    here_all Lift.read ¡turf_valid ((depth_single ..).trans ¡hm) (¿b.safe).mom
  exact (Cusp.ActExec.act (A := op) (f := b.reel) (turfYY.map Turf.L)
    (here_all (¿r).1) (Lift.coeff hm c) b.page (fun a => b.size a) cx).congr
    (here_all congrArg (fun p : Page => p x) (¿r).2)

lemma head_page (cx : Comp H W x) :
    Comp H W (Dv (turf.L/2) b.reel x) := by
  have c : Comp H W (E := Mat 2 2) 1 :=
    .matrix_fixed fun _ _ => bit (.of_forall (fun [_] => by rw [Matrix.one_apply]; split <;> simp))
  simpa only [show WOp.single 0 (1 : Mat 2 2) = 1 by rfl,turn_one] using
    b.turned (m := 0) (.of_forall (fun [_] => by simp)) c cx

lemma hit (cx : Comp H W x) :
    Comp H W (Dv (turf.L/2) ((b.a.drive b.w b.l).tape 0) x) := by
  rcases b.pulse with ⟨m,i,j,h⟩ | ⟨_,_,_,_,h⟩
  · have c : Comp H W (Matrix.single i j (1 : ℝ)) :=
      .matrix_fixed fun _ _ =>
        bit (.of_forall (fun [_] => by rw [Matrix.single_apply]; split <;> simp))
    refine (b.turned (h.mono And.right) c cx).congr (here_all let he : (b.l : Pulse) = _ := (¡h).1; ?_)
    beta_reduce
    rw [he]
    change _ = Dv _ ((Pi.single 0 _ : ℤ → Page) 0) x
    rw [Pi.single_eq_same]; rfl
  · exact Comp.zero.congr (here_all by
      beta_reduce
      rw [show (b.l : Pulse) = _ from (¡h).1]
      change _ = Dv _ (0 : Page) x
      rw [map_zero]; rfl)

omit [Cusp.ActExec] in
lemma push (j : ℤ) [i : UIdx] [Query i] :
    (b.a.drive b.w b.l).tape j =
    max 0 (1 - |(j : ℝ)|) • (b.a.drive b.w b.l).tape 0 := by
  by_cases h : j = 0
  · simp [h]
  · rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast Int.one_le_abs h)), zero_smul]
    unfold Trial.drive
    cases b.l
    · exact Pi.single_eq_of_ne h _
    · rfl

lemma read (m : Bool) (j : Var ℤ) (cj : Comp H W (E := ℝ) j) (cx : Comp H W x) :
    Comp H W (Dv (turf.L/2) ((b.o m).tape j) x) := by
  cases m with
  | false => exact b.head_page cx
  | true =>
    refine ((b.head_page cx).add (Comp.smul Checker.dial.probe
      ((Comp.zero.max (Comp.one.sub cj.abs)).smul (b.hit cx)))).congr (here_all ?_)
    change _ = Dv _ (b.reel + Dial.probe dial • (b.a.drive b.w b.l).tape j) x
    rw [b.push j, map_add,map_smul,map_smul]
    rfl

open Cusp

lemma tape_access (m : Bool) :
    TapeAccess turf S.P (max b.C 1) W (b.o m).tape where
  access _ e j _ cj cx := (b.mono e).read m j cj cx
  size a :=
    ⟨b.C, filter_all _ =>
      tape_mono (¡((b.guarded m).ev a)).tape (¡(b.safe.ev a)).pos (le_max_left ..) le_rfl,
      b.stdC.level_bound.mono (scale _)⟩

/-! ## Playback -/

lemma plays [LocatorAPI] [CookExec] [EmitAPI] [EmitExec] : b.Plays := by
  intro m t y ct cy
  refine ⟨b.err m ct, ?_⟩
  simp only [EmitAPI.play]
  exact EmitExec.play goodTurf
    ((b.std fun _ s => (s.cut,s.P)).map₂ b.stdC fun z r => (z.1,z.2,max r 1))
    (b.booth.mono fun h => one_pos.trans_le h.live.one)
    (.of_forall (one_pos.trans_le (le_max_right ..)))
    (rat ((b.std fun _ s => s.cut).mono YY_le_TicketLvl) (b.booth.mono fun h => h.cut))
    b.period (b.view m ct) (fun a => b.view_warm m a) (b.tape_access m) (coords4 ct cy)

end Bus

/-! ## Optics near the reference -/

open Bichar

section
open SmoothBranching.Extensions
open _root_.Filter
open scoped Topology

lemma via_cube {u : Field} {n : ℕ} {l : Filter Field} {D : Set (V 4)}
    (ref : MR.Clean n D u) (g : ∀ z ∈ D, Reduced.Good (u.uncurry z)) (o : IsOpen D)
    (h : ∀ ε > 0, ∀ᶠ v in l, Iso (n+1) univ (v-u) ε) :
    MetLimit n (Ha.met u) D l Ha.met := by
  have zero : MR.Approach n D l (fun v => v-u) 0 := by
    intro x _
    refine ⟨contDiffAt_const, fun hk _ => ?_, fun k hk => ?_⟩
    · filter_upwards [tendsto_fst.eventually (h 1 one_pos)] with y hy
      exact (cube_at hy (Nat.lt_succ_self n) y.2).1.of_le hk
    · change Tendsto _ _ (𝓝 (iteratedFDeriv ℝ k 0 x))
      rw [iteratedFDeriv_zero]
      refine Metric.tendsto_nhds.mpr fun ε pos => ?_
      filter_upwards [tendsto_fst.eventually (h (ε/2) (half_pos pos))] with y hy
      rw [Pi.zero_apply,dist_zero_right]
      exact lt_of_le_of_lt ((iteratedFDeriv_le_jnorm (show k ≤ n by exact_mod_cast hk)).trans
        (cube_at hy (Nat.lt_succ_self n) y.2).2) (half_lt_self pos)
  have a : MR.Approach n D l (fun i => i) u := by
    simpa only [sub_add_cancel,zero_add] using zero.add ref.approach
  have slice (x) (hx : x ∈ D) : Sliced (Ha.met u x) := (Reduced.sliced_decode _).mpr (g x hx)
  exact ⟨o,slice, fun x hx =>
    (a.tends_met x hx).tendsto.eventually_sliced (slice x hx)
      (.of_forall (fun _ => MR.symm_met ..)), a.tends_met⟩

lemma scenery {u v : Hy Field} {n : Hy ℕ} {D : Hy (Set (V 4))} {r R : Hy ℝ}
    (sn : Std YY n) (su : Std YY u) (sd : Std YY D)
    (hn : Ev (2 ≤ n ∧ n < bar turf 790)) (tiny : r ≺[Budget.level YY] 1)
    (hv : Ev (Iso (bar turf 790) univ v R))
    (delta : Ev (Iso (bar turf 790) univ (v-u) r))
    (g : Ev (∀ z ∈ interior D, Reduced.Good (u.uncurry z))) :
    Scenery n (Ha.met u) (interior D) (Ha.met v) := by
  have t : Ev (∀ ε > 0, ∀ᶠ x in (distAt YY v : Filter Field), Iso (n+1) univ (x-u) ε) := by
    rw [Std.ev_forall (k := YY)]
    · intro ε s
      rw [ev_imp]
      intro p
      have small : Ev (r ≤ ε) := by ugrow [tiny,p,(s.map Inv.inv).level_bound]
      exact (mem_distAt (s := {x | Iso (n+1) univ (x-u) ε}) (by ustd [su,sn,s])).mpr
        (filter_all _ => Iso_valid.mono (Iso_of_le ¡delta (¡hn).2) ¡small)
    · ustd [su,sn,std_distAt (k := YY) (x := v)]
  refine .of_limit (hn.mono And.left) sn (su.map _) (sd.map _) (.const Ha.met)
    (inHalo_distAt YY v) (filter_all _ => via_cube (by
      have c := Iso_valid.sub ¡hv ¡delta
      rw [sub_sub_cancel] at c
      exact fun z _ => (cube_at c (¡hn).2 z).1) ¡g isOpen_interior ¡t)
end

lemma Pane.oracle [Session] {W : Work} {K : Hy (Set (V 3))} {u v : Var Field}
    (p : Pane W K u v) {D : Hy (Set (V 4))}
    (d : Ev (∀ z ∈ interior D, sp z ∈ K)) :
    MetricOracle .high W (Ha.met v) (interior D) :=
  fun _ e _ cz m => (p.mono e).met cz (Here.of fun a =>
    filter_all _ => (¡d) _ ¡((m a).1))

/-! ## Reference calibration -/

abbrev hall : Set (V 4) := {x | sp x ∈ Ha.ki}

structure Belt [Hb.Skill] {θ : Turf} (s : Console θ) (D : Set (V 4)) : Prop where
  cut : 3 * s.cmd.job.loss < bar θ 790
  tier : s.cmd.job.tier = .top
  a : s.cmd.job.a = θ.a
  period : s.cmd.job.P = s.P
  works : s.cmd.kit.Works s.cmd.job s.cmd.job.loss
  ready : s.cmd.kit.Ready s.cmd.job
  accepts : s.cmd.kit.Accepts s.cmd.job hall s.I s.cmd.knobs 0
  zone : ∀ z ∈ interior D, sp z ∈ Ha.ke s.cap
  armed : s.cmd.job.pinned = true → s.cmd.device.Armed s.E s.P 1 D
  shape : s.cmd.job.pinned = true → 0 < s.cmd.device.shape s.E s.P
  dir (i) : ∃ q : ℚ, s.cmd.device.dir i = q

lemma accepts {k : Hb.MarkKit} {j U g z u} (h : k.Accepts j U g z u)
    (d : interior U ⊆ hall) : k.Accepts j hall g z u := by
  have i := interior_maximal d isOpen_interior
  exact {
    bridges := ⟨h.bridges.pass, fun n hn => (h.bridges.keep n hn).trans i⟩
    safe := fun f hf =>
      let r := h.safe f hf
      ⟨⟨r.1.lives, fun t ht => i (r.1.mem t ht)⟩,r.2⟩
    reader := h.reader
    within := fun x hx y hy =>
      let r := h.within x hx y hy
      ⟨r.lives, fun t ht => i (r.mem t ht)⟩
    valid := h.valid }

section
variable [Studio] [Cusp.Engine] [DeskService]
variable [Cal.CoreSeed] [Costumer] [Spotlight] [CostumerAPI] [MasterCasting]
variable [Pressing] [Tracks] [Gear.Climate] [DeskMaker]
variable [Hb.Skill] [Accessories] [Stage] [Cal.SiteCore] [Cal.SiteData] [PrimedAPI] [StoryAPI]

lemma belt : Ev (∃ D, Belt S D) := filter_all _ => by
  obtain ⟨U,D,w⟩ := (¡equipped).wired
  have p := ¡primed
  have k := p.keyed
  have e := p.rendered.bare.story.legit.depth
  have l : S.cmd.job.loss = turf.J + 4 * turf.a + 150 := by
    rw [k.job]
    change environ.design.J + 4 * turf.a + 150 = _
    rw [e]
    rfl
  have a := accepts w.reads.accepts w.west
  rw [k.slip] at a
  have v := (¡turf_valid).tower
  exact ⟨D, by rw [l]; upar at v, by rw [k.job]; rfl, by rw [k.job]; rfl,
    w.period, k.works.of_le (by change _ ≤ turf.S; rw [l]; upar at v),
    p.ready,a,w.east,w.reads.armed,w.reads.shape,p.dir⟩
end

section
variable [Studio] [Cusp.Engine] [DeskService]
variable [Cal.CoreSeed] [Costumer] [Spotlight] [CostumerAPI] [MasterCasting]
variable [Tracks] [Stage] [PrimedAPI]
variable [Cal.BootPlan] [Cal.CorePlan] [Cal.BootPlanOK] [WriterMap] [Built] [Cal.BootSpecs]

lemma boot [Session] {W : Work} : Hb.Design.Request .high W S.cmd.job.c S.cmd.job.d := by
  have e : Ev (S.cmd.job.d = Cal.BootPlan.plan.design) := filter_all _ => by
    rw [(¡primed).keyed.job]
    exact congrArg (·.design) ¡Cal.CorePlan.plan
  exact {
    rate := fun {n} _ =>
      (Cal.BootExec.rate n).congr (here_all congrArg (·.rate n) (¡e).symm)
    normal := fun {a} _ =>
      (Cal.BootExec.normal a).congr (here_all congrArg (·.normal a) (¡e).symm)
    target := fun {l m} _ _ => (Cal.BootExec.target l m).congr
      (here_all congrArg (fun d => Taylor.coeff (d.target l) m) (¡e).symm) }
end

lemma hall_periodic (P : ℝ) :
    Function.Periodic (fun x => x ∈ interior hall) (tx P 0) := by
  intro x
  let f := Homeomorph.addRight (tx P (0 : V 3))
  have e : f ⁻¹' hall = hall := by
    ext y
    change sp (y + tx P 0) ∈ Ha.ki ↔ sp y ∈ Ha.ki
    rw [sp_add,sp_tx,add_zero]
  change (x ∈ f ⁻¹' interior hall) = _
  rw [f.preimage_interior,e]

/-! ## Meter requests -/

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W : Work} (b : Bus W)
open Hb.MarkKit

variable [Hb.Skill] {D : Hy (Set (V 4))} (e : Ev (Belt S D))
include e

include b in
lemma reference :
    Reference S.cmd.job S.cmd.kit hall S.I S.cmd.knobs where
  job := b.std fun _ s => s.cmd.job
  kit := b.std fun _ s => s.cmd.kit
  region := .const _
  metric := b.std fun _ s => s.I
  knobs := b.std fun _ s => s.cmd.knobs
  a := Cusp.goodTurf.head.congr (e.mono fun h => h.a.symm)
  top := e.mono fun h => h.tier
  echoes := .of_forall (hall_periodic _)
  works := e.mono fun h => h.works
  ready := e.mono fun h => h.ready
  accepts := e.mono fun h => h.accepts

lemma close [Point] (a : Active W) :
    Close S.cmd.job hall S.I S.cmd.knobs (Ha.met b.a.base.u) (b.a.knobs b.w) b.q.slip where
  scenery := scenery (R := b.C)
    (b.std fun _ s => 3 * s.cmd.job.loss)
    (b.std fun _ s => s.u) (.const hall)
    (e.mono fun h => ⟨by unfold Hb.Job.loss; omega, h.cut⟩) b.tiny
    ((b.ready.ev a).mono fun h => h.canon.bound.2.1.1.1)
    ((b.ready.ev a).mono fun h => h.canon.near.2.1.1.1)
    (b.booth.mono fun h z hz => h.live.studio.good _ _ (show z ∈ hall from interior_subset hz))
  periodic := filter_all _ => by
    rw [(¡e).period]
    exact MR.periodic_met (¡(b.ready.ev a)).canon.looped.u
  knobs {w} hw := by
    have sw : Std YY w := (b.std fun _ s => (s.cmd.job.keys : Set _)).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) hw
    rw [NearStd.iff_dist ((b.std fun _ s => s.cmd.knobs).app sw)]
    simp only [Real.dist_eq]
    ugrow [(b.safe.ev a).mono (fun h => h.knobs w),b.tiny]
  slip {n} _ := by
    have s : Ev (|b.q.slip n| ≤ b.r) := (b.safe.ev a).mono fun h => h.slip n
    ugrow [s,b.tiny]
  width _ := (b.req.wide a).mono fun h => h _

lemma request :
    Request .high W S.cmd.job S.cmd.kit hall S.I S.cmd.knobs
      (Ha.met b.a.base.u) (b.a.knobs b.w) b.q.slip where
  ref := b.reference e
  close := b.close e
  period := b.period.congr (here_all (¡e).period.symm)
  metric := (b.pane_I false).oracle (.of_forall (fun z hz => show z ∈ hall from interior_subset hz))
  knobs _ := b.knobs _
  slip _ := b.req.slip _

omit e [Hb.Skill] in
lemma extras (d : Hb.Design.Request .high W S.cmd.job.c S.cmd.job.d) :
    Extras .high W S.cmd.job b.η where
  design := d
  close _ := b.tilt.tiny _
  tilts _ := b.tilt.read _

lemma pin (sd : Std YY D) (hp : Ev (S.cmd.job.pinned = true)) :
    Pin.Device.Ready .high W S.cmd.device S.E S.P D (Ha.met b.a.v) S.P where
  device := b.std fun _ s => s.cmd.device
  ref := b.std fun _ s => s.E
  period₀ := b.std fun _ s => s.P
  region := sd
  armed := filter_all _ => (¡e).armed ¡hp
  metric := b.pane_E.oracle (e.mono fun h => h.zone)
  direction := .pi_fixed fun i =>
    rat ((b.std fun _ s => s.cmd.device.dir i).mono YY_le_TicketLvl)
      (e.mono fun h => h.dir i)
  period := b.period
  scenery a := scenery (R := b.C)
    (.const 3) (b.std fun _ s => s.v) sd
    (turf_valid.mono fun h => ⟨by decide, by upar at h.tower⟩) b.tiny
    ((b.ready.ev a).mono fun h => h.canon.bound.1.2)
    ((b.ready.ev a).mono fun h => h.canon.near.1.2)
    (filter_all _ => fun _ hz => (¡b.booth).east.good _ _ ((¡e).zone _ hz))
  close _ := .refl (b.std fun _ s => s.P)

end Bus

/-! ## Assembling the meter arrays -/

lemma fin_array {P : Plan} {W : Work} {I : Type} (s : Hy (Finset I)) (f : Var (I → ℝ))
    (h : ∀ i : Hy I, Ev (i ∈ s) → Comp P W (f i)) :
    Comp P W (fun i : s => f i) := by
  refine Comp.pi_option (d := 0) ?_
  intro i
  have p : Ev ((i : Option s) = none ∨ ∃ a : I, ∃ m, i = some ⟨a,m⟩) := .of_forall (fun [_] => by
    cases i with
    | none => exact .inl rfl
    | some a => exact .inr ⟨_,a.prop,rfl⟩)
  rcases ev_or.mp p with e|e
  · exact Comp.zero.congr (here_all by beta_reduce; rw [¡e]; rfl)
  obtain ⟨a,t⟩ := ev_exists.mp e
  exact (h a (t.mono fun ⟨m,_⟩ => m)).congr (here_all by
    obtain ⟨m,r⟩ := ¡t
    beta_reduce
    rw [r]; rfl)

namespace Bus
variable [Studio] [Cal.Device] [Cal.Program] [Cusp.Engine] [Session] {W : Work} (b : Bus W)

abbrev cmd : Var Cmd := b.a.cmd b.w b.η
abbrev run : Vars (Run turf) := b.a.run b.w

def error : Var (Meter → ℝ) := fun i => b.run.outputs b.cmd i - b.q.target i

variable [Hb.Skill] [Hb.MarkExecAPI] {D : Hy (Set (V 4))} (e : Ev (Belt S D))
include e

lemma detach (i : Hy Code.Node) (m : Ev (i ∈ S.cmd.job.c.nodes)) :
    Comp H W (b.run.detune b.cmd i) :=
  let h := (b.request e).compute
  (h.detune m).add ((h.opening m).pow 2)

variable [StageTheory] [Pin.ExecDeviceAPI]
  (sd : Std YY D) (d : Hb.Design.Request .high W S.cmd.job.c S.cmd.job.d)
include sd d

lemma entry (i : Hy Meter) (m : Ev (i ∈ S.board)) :
    Comp H W (b.error i) := by
  have c : Ev (S.cmd.job.pinned = true ∧ i = Meter.pin ∨
      (∃ r ∈ S.cmd.job.rows, i = Meter.row r) ∨
      (∃ j ∈ S.east.cells S.P, i = Meter.alloc j)) := m.mono fun h => by
    revert h
    cases i with
    | pin => exact fun h => .inl ⟨(pin_mem_board ..).mp h, rfl⟩
    | row _ => exact fun h => .inr (.inl ⟨_, (row_mem_board ..).mp h, rfl⟩)
    | alloc _ => exact fun h => .inr (.inr ⟨_, (alloc_mem_board ..).mp h, rfl⟩)
  have done (j : Hy Meter) (h : Ev (i = j)) (c : Comp H W (b.error j)) : Comp H W (b.error i) :=
    c.congr (here_all congrArg b.error (¡h).symm)
  rw [ev_or,ev_or,ev_exists,ev_exists] at c
  rcases c with p|⟨r,h⟩|⟨j,h⟩
  · have hp := p.left
    exact done _ p.right (((b.pin e sd hp).compute.scale
      (filter_all _ => ((¡e).shape ¡hp).ne')).sub b.req.pin)
  · exact done _ h.right (((b.request e).eval (b.extras d) h.left).sub .zero)
  · have s : Std YY j :=
      (b.std fun _ s => (s.east.cells s.P : Set _)).of_mem_finite
        (.of_forall (Finset.finite_toSet _)) h.left
    exact done _ h.right ((b.output _ (s.map Prod.fst) j.2).sub .zero)

lemma measures : b.Measures :=
  (fin_array _ (b.run.detune b.cmd) (b.detach e)).pair
    (fin_array _ b.error (b.entry e sd d))

end Bus

/-! ## Evaluation -/

variable [Studio] [Cusp.Engine] [DeskService]
variable [Cal.CoreSeed] [Costumer] [Spotlight] [CostumerAPI] [MasterCasting]
variable [Pressing] [Tracks] [Gear.Climate] [DeskMaker]
variable [Hb.Skill] [Accessories] [Stage] [Cal.SiteCore] [Cal.SiteData] [PrimedAPI] [StoryAPI]
variable [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master]
  [Page.Alphabet] [Ha.Recorder] [MasterSimple] [StockParams] [Ha.RecordPlay] [Page.Copy]
variable [Cal.BootPlan] [Cal.CorePlan] [Cal.BootPlanOK] [WriterMap] [Built] [Cal.BootSpecs]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI] [Cusp.EmitExec] [Cusp.CookExec] [Cusp.ActExec]
  [Hb.MarkExecAPI] [Pin.ExecDeviceAPI] [StageTheory] [Ha.SwitchPlay] [He.DampAPI]

theorem makeScoreAPI : ScoreAPI where
  eval h := via_bus h fun b => by
    obtain ⟨D,s,e⟩ := (b.std fun _ s => Belt s).ev_exists.mp belt
    exact b.score (fun _ g => g.plays) (b.measures e s boot)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Checker.makeScoreAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
