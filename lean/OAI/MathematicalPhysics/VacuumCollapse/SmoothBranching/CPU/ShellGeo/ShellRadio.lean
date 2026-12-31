module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo.ShellHousing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.ArenaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch

/-!
# Reading the annual optical headers (Cl)

All times are absolute calendar times. We can read at a time if a
residue (needn't be reduced) modulo the calendar period is feasible.
We can read transport along an interval if in addition to a residue
for the start, the actual duration is feasible.

This file abstracts access to a ticket in a `Radio` predicate
to decouple from the specifics of the sessions and inputs. We
use it for both

* evaluation along stacks: centered at the write-cycle origin;
* comparison across plate boundaries: the twin high precision session.
  Feasibility is a proxy for equality up to all powers; such equality
  then propagates automatically to *everything* computable from the
  request.

Assembly providers towards the end:

* `RedOK` and `Geo` (charts, LC fields and their variations)
* `Feed` (optical transport)
* `ArenaSlot` and `PortOK` (calibrations seen by a writer)

Bounds on the headers themselves come from `Housing`; here we
supply feasibility and hence agreement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Filter Set Topology Ultra Param Feas Stab Cusp Cal EAlg WJ Bridge
open Ultra.Budget (level)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast

sb_fix_matrix
attribute [local instance] redRead

variable [Device]
section
variable [Session]

def At (p : Precision) (W : Work) (t : Var ℝ) : Prop :=
  ∃ i : Var ℤ, Comp (plan p) W (t - cal.time i)

structure Spot (p : Precision) (W : Work) (x : Var (V 4)) : Prop where
  time : At p W (x 0)
  sp : Comp (plan p) W (sp x)

variable {p : Precision} {W V' : Work} {x : Var (V 4)} {t u : Var ℝ}

lemma At.add (h : At p W t) (c : Comp (plan p) W u) : At p W (t+u) :=
  h.imp (fun _ a => (a.add c).congr (here_all sub_add_eq_add_sub ..))

lemma At.diff (h : At p W t) (c : Comp (plan p) W (u-t)) : At p W u := by
  simpa only [add_sub_cancel] using h.add c

lemma At.mono (h : At p W t) (e : V' ⊒[model] W) : At p V' t :=
  h.imp (fun _ a => a.mono e)

lemma At.axis (h : At p W t) : Spot p W (tx t 0) :=
  ⟨h, .zero⟩

lemma Spot.add (h : Spot p W x) {y : Var (V 4)}
    (c : Comp (plan p) W y) : Spot p W (x+y) :=
  ⟨h.time.add (c.app 0), h.sp.add c.sp_chart⟩

omit [Device] in
lemma recenter (c : Comp (plan p) W (sp x))
    (d : Comp (plan p) W (x 0 - t)) :
    Comp (plan p) W (x - tx t 0) :=
  (d.tx_chart c).congr (here_all by dsimp only; rw [← sub_zero (sp x), tx_sub, tx_sp])

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

structure Tuning (p : Precision) (W : Work) (s : Var Plate) : Prop where
  rates : Comp (plan p) W (inp s).r
  slots {t : Var ℝ} : At p W t → Comp (plan p) W ((inp s).q t)
  field {x : Var (V 4)} : Spot p W x → Here W (rad (sp x) < 0.12) →
    Comp (plan p) W (j1 (inp s).u.uncurry x)
  lin {x : Var (V 4)} : Spot p W x → Here W (rad (sp x) < 0.12) →
    Comp (plan p) W (linT (ticket s) x)

def Radio (p : Precision) (W : Work) (s : Var Plate) : Prop :=
  ∀ ⦃V' : Work⦄, V' ⊒[model] W → Tuning p V' s

variable {s : Var Plate}

lemma Radio.self (h : Radio p W s) : Tuning p W s := h .rfl

variable [Engine] [Cabin]

omit [Device] [Session] in
lemma axis_here (s : Var Plate) (t : Var ℝ) : Here W (dome s (tx t 0)) :=
  .of fun _ => (Cabin.nest s).center t

omit [Device] [Session] in
lemma radius_here (d : Here W (dome s x)) : Here W (rad (sp (C s x)) < 0.12) :=
  .of fun a => (Cabin.nest s).radC (d.ev a)

/-! ## Feasible reads and transport -/

namespace Tuning

variable [Frame.SlotExecAPI] (h : Tuning p W s)
include h

omit [Engine] [Cabin] in
lemma chart (b : Spot p W x) : Spot p W (C s x) :=
  ⟨b.time, (Frame.comp_slot goodTurf.head (h.slots b.time).fst).X b.sp⟩

lemma unchart (b : Spot p W x) : Spot p W (U s x) :=
  ⟨b.time, .slot_inv goodTurf.head (h.slots b.time).fst b.sp
    (fun _ => (Cabin.nest s).slot _)⟩

omit [Engine] [Cabin] in
lemma tip (b : At p W t) : Spot p W ((inp s).tip t) :=
  h.chart b.axis

lemma field_tip (b : At p W t) : Comp (plan p) W (tipField s t) :=
  h.field (x := C s (tx t 0)) (h.chart b.axis)
    (radius_here (x := tx t 0) (s := s) (axis_here s t))

lemma view [ViewExec] (b : At p W t) : ViewComp p W ((inp s).view t) :=
  ViewExec.view (w := (inp s).view t) goodTurf
    (Comp.prod (t := (inp s).view t) h.rates
      (Comp.prod (t := ((inp s).view t).2) (h.slots b) (h.field_tip b).fst))
    (fun _ => (Cabin.nest s).view t)

/-- Chart-pull jet by finite differences in a recentered coordinate;
no need to bound absolute time. -/
lemma pull (c : Spot p W x) (hx : ∀ [Point], Active W → Lim ‖sp x‖) :
    Comp (plan p) W (j2 (fun z => U s z - tx (x 0) 0) x) := by
  refine .wave2 _ _ ?_ ?_
  · intro _ a y d
    have d' : ‖y‖ ≺[level YY] 1 :=
      fun q => d (q.mono (Budget.level_mono YY_le_TicketLvl))
    have j : JetAt (level YY) depth 1 id y := JetAt.id d'.bound
    have z : Lim ‖sp (x+y)‖ :=
      ((JetAt.const (hx a)).add (j.map (spCLM 3))).val
    have q : JetAt (level YY) depth 1 (fun z => z 0 - x 0) (x+y) :=
      (((jcen (x+y)).apply 0).add (.const (j.apply 0).val)).congr
        (.of_forall (Eventually.of_forall fun _ => by simp [← sub_sub]))
    change JetAt _ _ _ (fun z => tx (z 0) (sp (U s z)) - _) _
    simp only [← tx_sub, sub_zero]
    exact (((q.prodMk ((Cabin.nest s).charts z).snd).map (txCLE 3).toContinuousLinearMap).of_le
      (by upar)).mono_budget (level_le_sub.trans p.sub_le)
  · intro y k _
    exact recenter (h.unchart (c.add k)).sp
      ((k.app 0).congr (here_all (add_sub_cancel_left ..).symm))

lemma mask (c : Spot p W x) (d : Here W (dome s x)) {l : Var (LC SymIx ℝ)}
    (f : Comp (plan p) W l) :
    Comp (plan p) W (maskLC s x l) :=
  (f.lc_push (h.pull (h.chart c) fun a =>
    ((Cabin.nest s).charts ((Cabin.nest s).limit (d.ev a))).fst.val)).congr
    (here_all push_sub ..)

lemma lc (c : Spot p W x) (d : Here W (dome s x)) :
    Comp (plan p) W (act s x) :=
  h.mask c d (h.lin (h.chart c) (radius_here d))

lemma mixed (c : At p W t) : Comp (plan p) W (mixer s t) :=
  (Comp.ofNat.neg.mul (h.lc c.axis (axis_here ..)).lc_w)

variable [LocatorAPI] [AlignAPI] [TransportAPI]

lemma connection (c : At p W t) : Comp (plan p) W (conn s t) := by
  refine ((h.lc c.axis (axis_here ..)).lc_R h.rates ?_).congr
    (.of fun _ => (Cabin.nest s).conn_eq.mono (fun e => (congrFun e _).symm))
  intro _ _
  exact (((Cabin.nest s).mixed t).2.trans
    ((Budget.Bound.const (-2)).mul_left (.refl _))).mono (level_le_sub.trans p.sub_le)

end Tuning

namespace Radio

variable [Frame.SlotExecAPI] [Cal.Program] [Built] [AnnualOK] [DrumClean]
  [LocatorAPI] [AlignAPI] [TransportAPI]

variable (h : Radio p W s)
include h

lemma transport (c : At p W u) (d : Comp (plan p) W (t-u)) (e : Here W (u ≤ t)) :
    Comp (plan p) W (flow s t u) := by
  refine .flow _ YY_le_TicketLvl (conn s) (flow s) d e
    (here_all fun _ => Input.K_self _) (.of ?_) (.of ?_) ?_ ?_ ?_
  · intro _ _
    obtain ⟨_, _, q⟩ := (Cabin.nest s).split
    exact q.mono (fun b _ _ _ _ _ => (b.K_mul ..).symm)
  · intro _ _
    obtain ⟨_, _, q⟩ := (Cabin.nest s).split
    exact q.mono (fun b _ _ _ => b.K_hdr ..)
  · exact fun _ z => ((Cabin.nest s).connection z).of_le (by upar)
  · exact fun _ _ _ ht => ((Cabin.nest s).flows ht).val
  · exact fun _ ext _ ct _ => (h ext).connection ((c.mono ext).diff ct)

/-- Slow projection, computed from the evolution and an initial lift.
Multiplying the projection by a time-dependent rotation reduces to a
purely stationary slow mode. The fast complement decays exponentially,
so reading forward transport suffices (`slow_projection`). -/
lemma slow [ViewExec] (c : At p W u) : Comp (plan p) W ((inp s).slow u) := by
  refine (Comp.slow_projection _ (fun t => flow s t u * lift s u)
    (fun t => (inp s).r.rot (-(t-u)) * (inp s).slow t)
    u (fun t => flow s t u) (.of ?_) ?_ ?_
    (fun t d e => (h.transport c d e).mat_mul (h.self.view c).J)
    (fun t => h.transport c)).congr (here_all by simp)
  · intro _ _
    obtain ⟨_, _, q⟩ := (Cabin.nest s).split
    filter_upwards [q] with _ b t _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (flow s _ _)]
    unfold flow lift
    rw [b.slow_K, Matrix.mul_assoc _ ((inp s).slow _), b.slow_J, Matrix.mul_one,
      Frame.Rates.rot_neg_mul]
  · intro _ _ t _
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (matrix_mul_bound ..)))
      ((Budget.Bound.const _).mul_left ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (Frame.Rates.norm_rot_le ..))).mul_left
          (((Cabin.nest s).slow t).val.mono (level_le_sub.trans p.sub_le))))
  · intro _ _
    obtain ⟨_, a, q⟩ := (Cabin.nest s).split
    refine ⟨10, .of_forall (by intro; norm_num),
      .of_le (.of_forall zero_le_one) (.of_forall (by intro; norm_num)), fun t ht =>
      .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
        ((a.level_bound.mono (level_le_sub.trans p.sub_le)).mul_left (.refl _))⟩
    filter_upwards [q, ht] with _ b f
    unfold flow lift
    simpa only [b.K_J, sub_self, neg_zero, Frame.Rates.rot_zero, Matrix.one_mul]
      using b.K_sub u t f

end Radio

section
open Low

variable {i : Var ℤ} {c : Var ℝ} {m : Var Fld}

section
omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine] [Cabin]

lemma valid (v : ValidTime W (start i) t) : At .low W t :=
  ⟨cal.write i, v.comp⟩

omit [Session] in
lemma alive_start [DeviceOK] [Scale] {i : Hy ℤ} (h : AliveStack i) :
    Alive (start i) :=
  AliveYear.alive (by simpa only [start, Calendar.year_time] using h.write.year)

lemma slope [DeviceOK] (v : ValidTime W c t) (g : FieldExec W c m)
    [Point] (b : Active W) (l : Alive c) : SlopeInput m 0 t :=
  ⟨.const _, (v.near b).alive l, fun _ d => g.read b _ ((v.near b).trans (.of_lim l.ok d))⟩

end

variable [Frame.SlotExecAPI] [Cal.Program] [Built] [AnnualOK] [DrumClean]
  [LocatorAPI] [AlignAPI] [TransportAPI] [ViewExec]

lemma Radio.reels (h : Radio .low W s) (v : ValidTime W (start i) t) :
    Reels W s (start i) t where
  slow := h.slow (valid v)
  lift := (h.self.view (valid v)).J
  conn := h.self.connection (valid v)
  mixed := h.self.mixed (valid v)
  flow _ f := h.transport (valid f)
    ((v.comp.sub f.comp).congr (here_all sub_sub_sub_cancel_right ..))

end

end

/-! ## Agreement of adjacent headers

Use the high-precision twin workload. After recentering times by
integer multiples of the period we can sample everything, including
a fixed incident variation, at fixed spatial coordinates.
-/

namespace Twin
open scoped Ultra.Grow
variable [Scale] (g : Huge TicketLvl hh⁻¹)
  [DeviceOK]

lemma time (t : Hy ℝ) : letI := Session.twin g; At .high blank t := by
  let := Session.twin g
  refine ⟨cal.cycle t, twin_const_real g _ (.trans (.of_le
    (.of_forall (sub_nonneg.mpr (cal.time_le _))) ?_)
    (std_cal_P.level_bound.mono level_le_powb))⟩
  exact .of_forall (sub_le_iff_le_add'.mpr ((cal.lt_time_add_one _).le.trans_eq
    (cal.time_add_one _)))

lemma spot {x : Hy (V 4)} (b : Lim ‖sp x‖) :
    letI := Session.twin g; Spot .high blank x :=
  letI := Session.twin g
  ⟨time g _, twin_const g _ (b.mono level_le_powb)⟩

omit [DeviceOK] in
lemma space (f : Hy (Bool → V 4)) (t : Hy ℝ)
    (gauge : Ev (∀ b, f b 0 = t))
    (h : letI := Session.twin g; Spot .high blank (f side)) :
    ‖f false - f true‖ ≺[powb] 1 := by
  let := Session.twin g
  have c := recenter h.sp (t := t)
    (Comp.zero.congr (.of fun _ => gauge.mono (fun a => (sub_eq_zero.mpr (a _)).symm)))
  simpa only [sub_sub_sub_cancel_right] using twin_get g (fun b => f b - tx t 0) c

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Engine] [Cabin]
  [Frame.SlotExecAPI]
  (s : Hy (Bool → Plate))

lemma red (h : letI := Session.twin g; Tuning .high blank (s side)) :
    AgreesRed (s false) (s true) := by
  let := Session.twin g
  refine {
    chart := fun {x} b => space g (fun i => C (s i) x) (x 0) (.of_forall fun _ => rfl)
      (h.chart (spot g b))
    unchart := fun {x} b => space g (fun i => U (s i) x) (x 0) (.of_forall fun _ => rfl)
      (h.unchart (spot g b))
    cut := ?_
    mixed := fun t => twin_get_real g (fun i => mixer (s i) t) (h.mixed (time g t)) }
  intro y _
  have e : Ev (RedRead.cut (s false) y - RedRead.cut (s true) y = 0) := by
    filter_upwards [(Cabin.nest (s false)).cut, (Cabin.nest (s true)).cut] with _ a b
    exact sub_eq_zero.mpr (congrArg (fun r => Cusp.mask r y) (a.trans b.symm))
  ugrow [e]

lemma frames (h : letI := Session.twin g; Tuning .high blank (s side))
    (voice : letI := Session.twin g;
      ∀ (m : Hy Fld) (a : Hy ℝ) (x : Hy (V 4)), SlopeInput m a (x 0) →
      Spot .high blank x → Here blank (dome (s side) x) →
      Comp (plan .high) blank (dab (s side) m x)) :
    FrameTwin (s false) (s true) := by
  let := Session.twin g
  have d {x : Hy (V 4)} (b : Ev (dome (s false) x)) : Here blank (dome (s side) x) :=
    .of fun _ => by
      filter_upwards [b, (Cabin.nest (s false)).cut, (Cabin.nest (s side)).cut] with _ a e f
      exact LE.le.trans a (e.trans f.symm).le
  have c {x : Hy (V 4)} (b : Ev (dome (s false) x)) :=
    spot g ((Cabin.nest (s false)).limit b)
  exact {
    rates := twin_get g (fun i => (inp (s i)).r) h.rates
    slots := fun t => twin_get g (fun i => (inp (s i)).q t) (h.slots (time g t))
    u := fun t => twin_get g (fun i => tipField (s i) t) (h.field_tip (time g t))
    tip := fun t => space g (fun i => (inp (s i)).tip t) t (.of_forall fun _ => rfl)
      (h.tip (time g t))
    act := fun {x} b => twin_get g (fun i => act (s i) x) (h.lc (c b) (d b))
    dab := fun {m a x} r b => twin_get g (fun i => dab (s i) m x) (voice m a x r (c b) (d b)) }

end Twin

/-! ## Sampling a direction

The drum can read a variation from local field samples. For evaluation
those samples are part of the input. For comparison the field is fixed
(i.e. common to both rows); the samples are feasible because they are
bounded and stable to negligible errors in their argument. For the
latter we have local jet control at points in a sensor range.
-/

section Direction

variable [Session] {p : Precision} {W : Work} {x : Var (V 4)}

omit [Device] in
private lemma hear (full : model.Full) (m : Hy Fld) (o : Hy (V 4))
    (j : ∀ [Point], Active W → ∀ y : Hy (V 4), Mic 0 x y → JetAt (plan p).poly 3 1 m y)
    (c : Comp (plan p) W (x - o)) :
    Comp (plan p) W (m x) := by
  refine (c.follow_map full (fun y => m (y+o)) ?_ ?_).congr (here_all by simp)
  · intro _ a
    simpa only [sub_add_cancel] using (j a _ (.refl x)).val
  · intro _ a y e
    simp only [sub_add_cancel]
    have d : ‖x-(y+o)‖ ≺[(plan p).poly] 1 := by
      simpa only [← sub_sub, sub_right_comm] using e
    have s : ‖x-(y+o)‖ ≺[level YY] 1 := fun h =>
      d (h.mono (level_le_sub.trans p.sub_le))
    refine fun h => d (h.trans (halo_lipschitz ?_ (Mic.refl (p := 0) x).1
      (by simpa only [norm_sub_rev] using s)))
    intro w b
    exact (j a w ⟨b, by simpa only [Real.rpow_zero] using b.bound.mono level_le_sub⟩).of_le
      (.of_forall (by intro; decide))

lemma Spot.visit (c : Spot p W x) (r : Here W (rad (SmoothBranching.sp x) < 0.12)) : DrumVisit p W x :=
  ⟨.of fun a => (r.ev a).mono (fun e => e.le.trans (by norm_num)),
    c.time.imp (fun _ h => recenter c.sp h)⟩

variable [DeviceOK]
open Low

lemma base_jet [Point] {x y : Hy (V 4)} {m : Hy Fld} {a : Hy ℝ}
    (g : SlopeInput m a (x 0)) (cheap : hh ^ a ≲[(plan p).poly] 1)
    (r : Ev (rad (sp x) < 0.12)) (d : DrumArea x y) :
    JetAt (plan p).poly 3 1 m y :=
  (((Jet.zero_iff.mp (slope_jet g d.time
    (d.radius (a := 0.12) (by norm_num) (by norm_num) (r.mono (·.le))))).of_le
      (by upar)).mono_budget p.sub_le).mono cheap

lemma field_voice {t : Var ℝ} {m : Var Fld} (f : FieldExec W t m)
    (v : ValidTime W t (x 0)) (c : Comp (plan .low) W (sp x))
    (l : ∀ [Point], Active W → Alive t)
    (r : Here W (rad (sp x) < 0.12)) :
    VoiceExec .low W x m where
  bound a _ := base_jet (slope v f a (l a))
    (by simp only [Real.rpow_zero]; exact .refl _) (r.ev a)
  sample _ e y d w := f.comp e y
    ⟨fun a => (v.near (a.up e)).trans (.of_lim session_ok (d a).time),
      .of (fun a => (d a).radius (a := 0.12) (by norm_num) (by norm_num)
        ((r.ev (a.up e)).mono (·.le))),
      (w.add ((recenter c v.comp).mono e)).congr (here_all sub_add_sub_cancel ..)⟩

lemma fixed_voice {m : Hy Fld} {a : Hy ℝ}
    (full : model.Full) (g : ∀ [Point], Active W → SlopeInput m a (x 0))
    (o : Hy (V 4)) (c : Comp (plan .high) W (x - o))
    (r : Here W (rad (sp x) < 0.12)) :
    VoiceExec .high W x m := by
  have j [Point] (b : Active W) (y : Hy (V 4)) := base_jet (y := y) (p := .high)
    (g b) (by rw [Precision.high_poly]; exact (session_ok.powb_rpow (g b).1).1) (r.ev b)
  refine ⟨j, ?_⟩
  intro _ e y d w
  exact hear full m o (fun a _ h => j (a.up e) _ ((d a).mic h))
    ((w.add (c.mono e)).congr (here_all sub_add_sub_cancel ..))

end Direction

section
/-! ## Tune from the station ticket -/

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
  [Cal.Program] [Built] [AnnualOK] [Engine] [Cabin] [DrumClean]

lemma read_cycle (s : Hy Plate) (t : Hy ℝ) (i : Hy ℤ) :
    Ev ((inp s).q (t - cal.time i) = (inp s).q t) := by
  have e : Ev ((take s).P = cal.P) :=
    (cleanTicket (AnnualOK.late _).tiny).period
  filter_upwards [(Cabin.nest s).live, e] with _ l e
  rw [Calendar.time, ← e]
  exact l.periodic.q.sub_int_mul_eq ..

variable [Listen] [TicketAccess] [DrumExec]

section
variable [Session] {p : Precision} {W : Work} {s : Var Plate}

set_option synthInstance.maxSize 192 in
lemma tune (h : Req.Feasible p W (actual s).req) : Tuning p W s where
  rates := h.rates
  slots {t} c :=
    let ⟨i, ci⟩ := c
    (h.slots ci).congr (.of fun _ => read_cycle s t i)
  field c r := ((c.visit r).state h).snd.fst
  lin c r := (c.visit r).lin h

lemma radio (h : Req.Feasible p W (actual s).req) : Radio p W s :=
  fun _ e => tune (h.mono e)

variable [Frame.SlotExecAPI] [DeviceOK]

lemma change_lc (h : Req.Feasible p W (actual s).req)
    {x : Var (V 4)} (c : Spot p W x) (d : Here W (dome s x))
    {m : Var Fld} {a : Var ℝ}
    (g : ∀ [Point], Active W → SlopeInput m a (x 0))
    (v : VoiceExec p W (C s x) m) :
    Comp (plan p) W (dab s m x) :=
  ((tune h).mask c d ((((tune h).chart c).visit (radius_here d)).dlin h v)).congr
    (.of fun b => ((Cabin.nest s).variation (g b) (d.ev b)).1.mono (·.eq_of_nhds.symm))

open Low

lemma exec {i : Var ℤ} (h : Req.Feasible .low W (actual s).req)
    (l : ∀ [Point], Active W → Alive (start i)) :
    FrameExec W (start i) s where
  rates := (tune h).rates
  slots v := (tune h).slots (valid v)
  tip v := ((tune h).tip (valid v)).sp
  u v := (tune h).field_tip (valid v)
  act v c := (tune h).lc ⟨valid v, c⟩
  dab {_ x} v c d f := change_lc (a := 0) h ⟨valid v, c⟩ d (fun b => slope v f b (l b))
    (field_voice (x := C s x) f v (((tune h).chart (x := x) ⟨valid v, c⟩).sp)
      l (radius_here d))

end

variable [Frame.SlotExecAPI] [DeviceOK] [Cal.ProgramOK]

lemma adjacent [Scale] {s z : Hy Plate}
    (hs : AlivePlate s) (hz : AlivePlate z) (e : Ev (cal.Adj s z)) :
    AgreesRed s z ∧ FrameTwin s z := by
  let g := hs.year.huge_ticket
  let := Session.twin g
  let r : Hy (Bool → Plate) := fun b => cond b z s
  have h := (AlivePlate.feasible (p := r) hs hz e).req
  refine ⟨Twin.red g r (tune h), Twin.frames g r (tune h) ?_⟩
  intro m a x b c d
  exact change_lc (a := a) h c d (fun _ => b)
    (fixed_voice (Session.twin_full g) (fun _ => b) (tx (x 0) 0)
      (recenter ((tune h).chart c).sp (Comp.zero.congr (here_all (sub_self _).symm)))
      (radius_here d))

variable [LocatorAPI] [AlignAPI] [TransportAPI]

theorem redOK : RedOK where
  geom _ := (Cabin.nest _).red
  agrees h g e := (adjacent h g e).1

variable [AnnualExec]

theorem geo : Geo where
  get _ := (Cabin.nest _).packet
  twin h g e := (adjacent h g e).2
  comp h := exec (h.plate.feasible Precision.low_enabled).req
    (fun a => alive_start (h.alive a))

omit [DeviceOK] [Cal.ProgramOK] in
theorem feed [ViewExec] : Feed where
  run _ _ _ c b r {_} _ := (Cabin.nest _).run c b r
  comp h := (radio (h.plate.feasible Precision.low_enabled).req).reels

end

/-! ## Optical headers at a write gate -/

open Write Low
variable [Bench] [Stock] [Annual] [Scope] [Venue] [Display] [Ribbons] [WriterMap]

@[instance_reducible] def port : Port where
  density := fun i l => ((inp (cal.labelStack i)).view (gateTime i l)).ρ

attribute [local instance] port

section
variable [Engine] [Cabin] [Cal.Program] [Built] [AnnualOK] [AnnualExec]
  [DrumClean] [DrumExec] [Listen] [TicketAccess] [Frame.SlotExecAPI] [Colors] [MarkReady]

theorem portOK [ViewExec] [TransportAPI] : PortOK where
  bound {_ i l} _ := by
    have h := Cabin.nest (cal.labelStack i)
    have w := (h.view (gateTime i l)).image (Q := (· ≠ 0)) (f := View.ρ)
      (stdT.map fun θ => vFTag (View.ρ (θ := θ)))
      (h.live.mono fun a _ b => ⟨(TransportAPI.facts a.valid b).rho.ne',
        (TransportAPI.smooth a.valid b).cd_ρ.continuousAt⟩)
    exact ⟨.trans (.of_abs_le (.of_forall (by intro; rw [abs_norm]; exact le_rfl))) w.lim, w.lower⟩
  comp h _ e := ((tune (h.plate.feasible Precision.low_enabled).req).view
    ⟨_, (MarkReady.comp h e).time⟩).ρ
  see {_ i l} _ := by
    obtain ⟨_, _, b⟩ := (Cabin.nest (cal.labelStack i)).split
    exact b.mono fun a v e => (a.slow_lor (gateTime i l) v e).trans (Matrix.smul_mulVec ..)

lemma slotComp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {j : Hy ℕ} {l : Hy Lane}
    (h : WriteHere W i b j) (e : Ev (l ∈ active)) : SlotComp W i l := by
  have s := tune (h.plate.feasible Precision.low_enabled).req
  have m := MarkReady.comp h e
  have t : At .low W (gateTime i l) := ⟨_, m.time⟩
  refine ⟨?_, fun c _ => s.mixed (t.add c)⟩
  intro x c _
  have a := s.chart (x := tx (gateTime i l + x 0) (sp x))
    ⟨t.add (c.app 0), c.sp_chart⟩
  exact ((recenter a.sp ((m.time.add (c.app 0)).congr (here_all sub_add_eq_add_sub ..))).sub
    m.mark).congr (here_all sub_sub_sub_cancel_right ..)

end

variable [Cal.Program] [Built] [AnnualOK] [Colors] [Playback] [Play.Plant]
  [ColorsTrace] [RibbonsOK] [WriterOK]

lemma aligned [Scale] {i : Hy ℤ} {l : Hy Lane} (j : Job i l) : SlotAligned i l := by
  have e : Ev ((jobRed i l).Aligned invHalf (rates (cal.labelStack i))
      (C (cal.labelStack i)) (gateMark i l)) := by
    filter_upwards [Play.Plant.rates, RibbonsOK.clean_mark, j.gate_mem, j.kind,
      ColorsTrace.aligned (AnnualOK.late (cal.labelStack i)).tiny] with _ r m g k a
    rw [r, gateMark, m, Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]
    exact a _ (Finset.mem_filter.mpr ⟨g,k⟩) _
  refine ⟨e.mono (·.center.symm), ?_⟩
  filter_upwards [e] with _ a t
  have z := a.Y_zero t
  rw [show (tx 0 0 : V 3) = 0 from map_zero (txCLE 2)] at z
  exact ⟨a.V_rate t, a.pure t, z, fun y => funext (a.Y_rate t y)⟩

variable [Engine] [Cabin] [AnnualExec] [DrumClean] [DrumExec] [Listen]
  [TicketAccess] [Frame.SlotExecAPI] [MarkReady]

theorem arenaSlot : ArenaSlot where
  aligned := aligned
  comp h _ e := slotComp h e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.ShellGeo.redOK
  SmoothBranching.CPU.ShellGeo.geo
  SmoothBranching.CPU.ShellGeo.feed
  SmoothBranching.CPU.ShellGeo.port
  SmoothBranching.CPU.ShellGeo.portOK
  SmoothBranching.CPU.ShellGeo.arenaSlot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ShellGeo
