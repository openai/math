module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec

/-!
# Computing on clean tickets

For recovering field jets we use `Comp.pds_std` through order two:
third derivatives controlled, with computable values infinitesimally
around the target, suffice.

We first compute for a point with known time. But time known modulo
period suffices too: translate the direction by a whole number of periods
(we will then know where to evaluate this shifted direction relative to
the target event), and everything else repeats.

For direction state transforms we use `Comp.fderiv` at locally warm
states.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 192

@[expose] public section
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Stab Ultra Param Ha EAlg WJ Feas Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

section
variable [Session] {p : Precision} {W : Work}
variable {x y : Var (V 4)} {m : Var Fld}

lemma hear (v : VoiceExec p W x m)
    (hy : ∀ [Point], Active W → DrumArea x y)
    (c : Comp (plan p) W (y - x)) :
    Comp (plan p) W (j2 m y) := by
  have around [Point] (a : Active W) (d : Hy (V 4)) (h : ‖d‖ ≺[Budget.level TicketLvl] 1) :
      DrumArea x (y + d) := by
    apply (hy a).mic
    unfold Mic
    simp only [add_sub_cancel_left, Real.rpow_zero]
    exact ⟨fun g => h (g.mono (Budget.level_mono YY_le_TicketLvl)),
      h.bound.mono session_ticket_le_sub⟩
  have calc_pd (l : List (Fin 4)) (hl : l.length ≤ 2) :
      Comp (plan p) W (pds l m y) := by
    refine Comp.pds_std m (.const l)
      (fun a d h => (v.bound a _ (around a d h)).of_le (.of_forall (by omega)))
      (fun d cd h => v.sample .rfl _ (fun a => around a d (h a)) ?_)
    simp only [add_sub_right_comm]
    exact c.add cd
  exact Comp.pair
    (.pair (calc_pd [] (by decide)) (.pi_fixed fun i => calc_pd [i] (by simp)))
    (.pi_fixed fun i => .pi_fixed fun j => calc_pd [i,j] (by simp))

lemma hear_self (v : VoiceExec p W x m) : Comp (plan p) W (j2 m x) :=
  hear v (fun _ => .refl _) (by simp only [sub_self]; exact .zero)

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK] [TicketAccess]
variable {q : Var Req}

lemma ticket_voice (h : Req.Feasible p W q) (c : Comp (plan p) W x)
    (r : Here W (rad (sp x) ≤ 0.13294)) :
    VoiceExec p W x (uT (factory q)) := by
  have radius [Point] (a : Active W) (y : Hy (V 4)) (e : DrumArea x y) : Ev (sp y ∈ ki) :=
    (e.radius (b := 0.13295) (by norm_num) (by norm_num) (r.ev a)).mono kiwi
  refine ⟨?_, ?_⟩
  · intro _ a y e
    have t := BoothOK.ticket (cleanTicket (h.tiny a))
    exact ((t.bound (radius a y e)).of_le (.of_forall (by omega))).mono_budget
      (level_le_sub.trans p.sub_le)
  · intro U g y e d
    have cy : Comp (plan p) U y := by
      simpa only [sub_add_cancel] using d.add (c.mono g)
    exact (h.mono g).u (cy.app 0) (.pi_fixed fun i => cy.app i.succ)
      (.of fun a => radius (a.up g) y (e a))

lemma ticket_feed (h : Req.Feasible p W q) (t : Var ℝ) {s : Hy Scene} (g : Fixed s) :
    Feed p W t s (Scope.u (factory q)) := by
  have rad' (y : Hy (V 4)) (e : Ev (y ∈ receiver s)) : Ev (rad (sp y) ≤ 0.13294) :=
    (e.and g.panel).mono fun b => (b.2.sensor _ b.1).trans (by norm_num)
  refine ⟨?_, fun _ k y cy _ e =>
    (hear_self (ticket_voice (h.mono k) cy (.of fun a => rad' y (e.ev a)))).fst⟩
  intro _ a y _ e
  have t := BoothOK.ticket (cleanTicket (h.tiny a))
  have f := t.firm ((rad' y e).mono fun l => kiwi (l.trans (by norm_num)))
  exact ⟨f.cd, f.lim, f.good⟩

end

def delay (m : Fld) (d : ℝ) : Ground G := fun t => Ground.curry m (t+d)

lemma uncurry_delay (m : Fld) (d : ℝ) :
    (delay m d).uncurry = fun y => m (y + tx d 0) := by
  funext y
  rw [Ground.uncurry_apply, delay, Ground.curry_apply, tx_shift, tx_sp]

lemma delay_jet (m : Fld) (d : ℝ) (y : V 4) :
    j2 (delay m d).uncurry y = j2 m (y + tx d 0) := by
  have g := Ground.uncurry_j2 (Ground.curry m)
  rw [Ground.uncurry_curry] at g
  rw [← g, ← Ground.uncurry_j2, Ground.uncurry_apply, Ground.uncurry_apply]
  change _ = (Ground.curry m).j2 (y 0 + d) (sp y + 0)
  rw [add_zero, j2_shift]; rfl

section
variable [Session] {p : Precision} {W : Work}
variable {x : Var (V 4)} {m : Var Fld}

lemma delayed_feed (v : VoiceExec p W x m)
    {d : Var ℝ} (c : Comp (plan p) W (x - tx d 0)) {s : Hy Scene} (g : Fixed s) :
    DirFeed p W (x 0 - d) s (delay m d) := by
  have ear [Point] (y : Hy (V 4)) (t : Lim (y 0 - (x 0 - d)))
      (r : Ev (y ∈ receiver s)) : DrumArea x (y + tx d 0) := by
    apply DrumArea.ear
    refine ⟨?_, ?_⟩
    · change Lim (y 0 + d - x 0)
      simpa only [sub_sub_eq_add_sub] using t
    · change Ev (rad (sp y + 0) ≤ _)
      simp only [add_zero]
      exact (r.and g.panel).mono fun e => e.2.sensor _ e.1
  constructor
  · intro _ a y t r
    have j := (v.bound a _ (ear y t r)).of_le (show Ev ((2 : ℕ) ≤ 3) from
      .of_forall (by omega))
    simp only [delay_jet]
    simp only [uncurry_delay]
    exact ⟨j.cd.mono fun f => f.comp (f := fun z => z + tx d 0) y (contDiffAt_id.add contDiffAt_const),
      (j.j2 (k := 0)).val⟩
  · intro U e y cy t r
    have z : Comp (plan p) U (j2 (delay m d).uncurry y) := by
      simp only [delay_jet]
      exact hear (v.mono e) (fun a => ear _ (t a) (r.ev a))
        (by simpa only [sub_sub_eq_add_sub] using cy.sub (c.mono e))
    exact z.fst

end

lemma Fixed.exhibit {s : Hy Scene} (g : Fixed s) : FixedPanel s :=
  ⟨g.std, g.panel.mono (·.shape.smooth), g.panel.mono (·.shape.timed), g.panel.mono (·.per)⟩

lemma bias_zero (r : Roll) : r.bias 0 = 0 := by funext; simp [Roll.bias]

section
variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK]
open BoothOK

lemma painted_periodic : Ev (painted.Periodic cal.P) :=
  right.mono fun h => h.periodic.roll_valid.periodic h.periodic.roll_span.symm h.periodic
    (fun _ => rfl)

variable [BoothExec] [Session] {p : Precision} {W : Work}

lemma bare_ready [StageTheory] : ReadyBoard p W bare :=
  ready_shrink std_booth std_period (right.mono (·.smooth)) (right.mono (·.timed))
    (right.mono (·.periodic)) (BoothExec.play p W)

lemma painted_ready [PeriodExec] : ReadyBoard p W painted := by
  have s := std_reel.mono YY_le_TicketLvl
  have e : EvalPaint (plan p) W painted.paint :=
    ⟨fun _ _ t _ x _ => Comp.roll_dell reel 0 t x,
     fun _ _ _ _ _ _ => .zero,
     fun _ _ _ ct x _ => ct.roll_send (x := x) s reel_valid PeriodExec.period,
     fun _ _ _ ct _ cx => ct.roll_recv cx s reel_valid PeriodExec.period⟩
  refine ⟨⟨painted, painted_fixed.exhibit, ?_, BoothExec.play p W, e⟩,
    fun _ _ _ _ _ => .zero, fun _ _ n _ => ?_⟩
  · exact here_all by simp only [panel, painted, Roll.scene, Roll.paint, bias_zero]
  · change Comp _ _ (reel.bias 0 n)
    simp only [bias_zero]
    exact .zero

variable [StageTheory] [TicketAccess] {x : Var (V 4)} {q : Var Req} {m : Var Fld}

lemma state_absolute (h : Req.Feasible p W q) (c : Comp (plan p) W x)
    (r : Here W (rad (sp x) ≤ 0.13294)) :
    Comp (plan p) W (stateT (factory q) x) := by
  have j := hear_self (ticket_voice h c r)
  have env := bare_ready.env (ticket_feed h (x 0) bare_fixed) x c
    (fun _ => by simp only [sub_self]; exact .zero)
  unfold stateT
  refine (env.congr (.of fun a => ?_)).pair j
  have g := ticket (cleanTicket (h.tiny a))
  filter_upwards [g.room_eq] with i e
  rw [e, room, uT, Ground.curry_uncurry]

lemma state (v : DrumVisit p W x) (h : Req.Feasible p W q) :
    Comp (plan p) W (stateT (factory q) x) := by
  obtain ⟨i, c⟩ := v.coord
  have r : Here W (rad (sp (x - tx (cal.time i) 0)) ≤ 0.13294) := by
    change Here _ (rad (sp x - 0) ≤ _)
    simpa only [sub_zero] using v.radius
  refine (state_absolute h c r).congr (.of fun a => ?_)
  have g := ticket (cleanTicket (h.tiny a))
  filter_upwards [g.state_periodic] with l e
  have d : (tx (cal.time i) 0 : V 4) = i • tx cal.P 0 := by
    exact (congrArg (txCLE 3) (show (cal.time i, (0 : V 3)) = i • (cal.P, 0)
      from by simp [Calendar.time, Prod.smul_mk, zsmul_eq_mul])).trans (map_zsmul ..)
  rw [d]
  exact (e.zsmul i).sub_eq x

lemma dstate [PeriodExec] (v : DrumVisit p W x) (h : Req.Feasible p W q)
    (b : VoiceExec p W x m) :
    Comp (plan p) W (dstateT (factory q) m x) := by
  obtain ⟨i, c⟩ := v.coord
  have a := painted_ready.denv (ticket_feed h _ painted_fixed)
    (delayed_feed b c painted_fixed) _ c (fun _ => by
      change Lim ((x 0 - cal.time i) - _)
      simp only [sub_self]; exact .zero)
  unfold dstateT
  refine (a.congr (.of fun e => ?_)).pair (hear_self b)
  have g := ticket (cleanTicket (h.tiny e))
  filter_upwards [g.dir_eq, g.periodic, painted_periodic] with l eqn pu per
  rw [eqn, dir, uT, Ground.curry_uncurry, Ground.uncurry_apply, Ground.uncurry_apply]
  have d := per.denv_shift orthodox (Ground.curry m) i (x 0 - (i : ℤ) * cal.P)
    (u := Scope.u (factory q))
  simp only [sub_add_cancel, pu.int_mul i _] at d
  have t : sp (x - tx (cal.time i) 0) = sp x := sub_zero _
  rw [t]
  exact congrFun d.symm _

end

section
variable [Session]

structure Recovered (p : Precision) (W : Work) (z : Var State) : Prop where
  value : Comp (plan p) W z
  warm [Point] : Active W → Warm State.Good z

namespace Recovered

variable {p : Precision} {W : Work} {z : Var State} (h : Recovered p W z) {d : Var State}
include h

lemma vary [Point] (a : Active W) (u : Hy State) (hu : ‖u‖ ≺[Budget.level TicketLvl] 1) :
    Warm State.Good (z + u) :=
  (h.warm a).perturb (by
    simp only [add_sub_cancel_left]
    exact fun g => hu (g.mono (Budget.level_mono YY_le_TicketLvl)))

lemma direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    {F : State → E} (s : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ F z))
    (e : ∀ {y : Var State}, Recovered p W y → Comp (plan p) W (F y))
    (c : Comp (plan p) W d) :
    Comp (plan p) W (fderiv ℝ F z d) :=
  Comp.fderiv F c (fun a y hy =>
    ((h.vary a y hy).jetAt (.const F) (.const 2)
      (s.mono fun b z g => (b z g).of_le (by decide))).mono_budget (level_le_sub.trans p.sub_le))
    fun y cy hy => e ⟨h.value.add cy, fun a => h.vary a y (hy a)⟩

lemma good [Point] (a : Active W) : Reduced.NearGood z.2.1.1 :=
  (near_where (h.warm a)).map (·.2.1.1)
    (fun _ _ => continuous_snd.fst.fst.continuousAt) fun _ g => g

lemma accel : Comp (plan p) W (Reduced.form.resid z) :=
  Reduced.comp_resid h.value h.good

lemma daccel (c : Comp (plan p) W d) :
    Comp (plan p) W (fderiv ℝ Reduced.form.resid z d) :=
  h.direction state_resid_cd accel c

lemma symbol : Comp (plan p) W (Reduced.form.lin z).a :=
  Reduced.comp_psym h.value.snd.fst.fst h.good

lemma lower {j : Var (Jet1 G)} (c : Comp (plan p) W j) :
    Comp (plan p) W ((Reduced.form.lin z).lower j) := by
  have e : Comp (plan p) W ((0, j, 0) : Var State) :=
    .pair .zero (.pair c .zero)
  refine (h.daccel e).neg.congr (.of fun a => ?_)
  filter_upwards [(h.good a).ev_good] with i g
  rw [← Reduced.lin_resid g]
  simp [LC.resid, boxJet]

lemma b (k : Fin 4) : Comp (plan p) W ((Reduced.form.lin z).b k) := by
  refine Comp.matrix_fixed fun r i => ?_
  have j : Comp (plan p) W ((0, Pi.single k (Pi.single i 1)) : Var (Jet1 G)) := by
    refine Comp.pair .zero (.pi_fixed fun a => ?_)
    simp only [Pi.single_apply]
    split
    · exact Reduced.comp_single i
    · exact .zero
  refine ((h.lower j).app r).congr (.of fun _ => .of_forall ?_)
  intro
  simp only [LC.lower, Matrix.mulVec_zero, add_zero]
  rw [Finset.sum_eq_single k, Pi.single_eq_same, Matrix.mulVec_single_one]
  · rfl
  · intro a _ e; rw [Pi.single_eq_of_ne e, Matrix.mulVec_zero]
  · simp

lemma c : Comp (plan p) W (Reduced.form.lin z).c := by
  refine Comp.matrix_fixed fun r i => ?_
  have j : Comp (plan p) W ((Pi.single i 1, 0) : Var (Jet1 G)) :=
    .pair (Reduced.comp_single i) .zero
  refine ((h.lower j).app r).congr (.of fun _ => .of_forall ?_)
  intro
  simp only [LC.lower, Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add,
    Matrix.mulVec_single_one]
  rfl

lemma lin : Comp (plan p) W (Reduced.form.lin z) :=
  h.symbol.pair ((Comp.pi_fixed h.b).pair h.c)

lemma dlin (c : Comp (plan p) W d) :
    Comp (plan p) W (fderiv ℝ Reduced.form.lin z d) :=
  h.direction state_lin_cd lin c

end Recovered
end

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK]
  [DrumClean] [BoothExec] [StageTheory] [TicketAccess]

lemma recovered [Session] {p : Precision} {W : Work} {x : Var (V 4)} {q : Var Req}
    (v : DrumVisit p W x) (h : Req.Feasible p W q) : Recovered p W (stateT (factory q) x) :=
  ⟨state v h, fun a => ((cleanTicket (h.tiny a)).atPoint
    ((v.radius.ev a).mono fun g => g.trans (by norm_num))).warm⟩

theorem recover [PeriodExec] : DrumExec where
  state := state
  accel v h := (recovered v h).accel
  lin v h := (recovered v h).lin
  dstate := dstate
  daccel v h b := (recovered v h).daccel (dstate v h b)
  dlin v h b := (recovered v h).dlin (dstate v h b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.recover

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
