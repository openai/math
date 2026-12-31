module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess

/-!
# Installing the actual drum

We paste tickets over time for the background. For the drum
equations we do not interpolate: we use calibration from one ticket
per period. Near any event we thus have an exact formula just using
the current calibration (with temporal margins at switches).

Forecasts with any nearby ticket suffice: nearby tickets
agree to arbitrary precision, and calibration errors can be
estimated with **two fixed panels**. The bare panel tells the value
on the current ticket exactly. Differences (varying the field,
holding the calibration constant) use the painted panel.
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

open Code

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [Annual]

def paste : Hy Fld :=
  fun x k => reel.trail (fun i => uT (ticket (cal.label i)) x k) (x 0)

@[instance_reducible] def install : Drum where
  U_d := paste
  env := room drumScene
  accel f := (drumScene.F (Ground.curry f)).uncurry
  lin f := (drumScene.lc (Ground.curry f)).uncurry

class Pasted [Drum] : Prop where
  eqn : Ev (U_d = paste)

theorem pasted : letI := install; Pasted :=
  letI := install
  ⟨.of_forall rfl⟩

theorem installed : letI := install; DrumActual :=
  letI := install
  ⟨.of_forall (fun _ => rfl), .of_forall (fun _ => rfl), .of_forall (fun _ => rfl)⟩

/-- Adjacent late plates print tickets agreeing to arbitrary precision. -/
class Ribbon : Prop where
  printed (p : Hy Plate) : CleanTicket (ticket p)
  adjacent [Scale] {p q : Hy Plate} {w : Hy ℝ} :
    AlivePlate p → AlivePlate q → Ev (cal.Adj p q) →
    Std YY w → Ev (0 < w) → TicketMatch w (ticket p) (ticket q)

variable [BoothOK] [Cal.DeviceOK]

theorem ribbon [Cal.ProgramOK] [Built] [AnnualOK] [TicketAccess] : Ribbon := by
  have g (p : Hy Plate) := cleanTicket (IsLate.tiny (AnnualOK.late p))
  refine ⟨g, ?_⟩
  intro _ p q w hp hq e s pw
  refine ⟨g p, g q, s, pw, ?_⟩
  intro x hx
  let a : Hy (Bool → Plate) := fun b => if b then q else p
  let h := hp.year.huge_ticket
  let t : Hy ℝ := x 0 - cal.time (cal.cycle (x 0))
  refine hp.ok.negl_iff.mp (twin_get h (fun b => uT (ticket (a b)) x) ?_) w s
  let := Session.twin h
  have r : ‖sp x‖ ≲[powb] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (hx.mono fun r => (norm_le_rad _).trans
      (r.trans (by norm_num)))
  have f := (AlivePlate.feasible (p := a) hp hq e).req.u
    (twin_const_real h t ((cycle_delay _).mono level_le_powb))
    (twin_const h (sp x) r) (.of_ev (hx.mono kiwi))
  refine f.congr (.of fun _ => ?_)
  exact (BoothOK.ticket (g (a side))).periodic.mono fun b =>
    congrFun ((b.int_mul _).sub_eq (x 0)) (sp x)

def reelField : Hy (ℤ → Fld) := fun i => uT (ticket (cal.label i))

def now : Hy (ℝ → Station) := fun t => ticket (cal.label (cal.cycle t))

variable [Ribbon]

section
omit [BoothOK]
variable [Scale] {tk : Hy Station} {t : Hy ℝ} (h : Forecast tk t)
include h

omit [Cal.DeviceOK] in
lemma ribbon_clean : CleanTicket tk :=
  let ⟨r, _, e⟩ := h.near
  let ⟨q, p, b⟩ := Ribbon.printed (cal.label (cal.cycle r))
  ⟨q, p, (e.and b).mono fun g => g.1.trans g.2⟩

variable [DrumClean] {a : Hy ℝ} {x : Hy (V 4)}

lemma ribbon_diff (s : Std YY a) {i : Hy ℤ}
    (e : (cal.cycle t : ℝ) - i ≲[powb] 1)
    (hx : Ev (rad (sp x) ≤ 0.13294)) :
    Jet (health+100) 0 a (reelField i - uT tk) x := by
  let := h.alive.ok.fact
  have cur : AliveCycle (cal.cycle t) := h.alive.year
  have c : AliveCycle i := cur.shift (by simpa only [neg_sub] using e.neg)
  obtain ⟨r, d, b⟩ := h.near
  have g : (cal.cycle r : ℝ) - i ≲[powb] 1 := by
    simpa only [neg_sub, sub_add_sub_cancel] using (cycle_sub_moderate d).neg.add e
  have m := MatchAt.of_all (fun _ =>
    Ribbon.adjacent c.plate (c.shift g).plate (c.year.adj g))
    (s.map (max 1)) (.of_forall (one_pos.trans_le (le_max_left ..))) (.of_forall le_rfl) hx
  refine ((m.diff.jet.of_le (.of_forall (by omega))).mono_cost
    (.of_forall (le_max_right ..))).congr ?_
  exact b.mono fun e => (congrArg (fun tk => reelField i - uT tk) e).eventuallyEq

lemma ribbon_heard (s : Std YY a) :
    Heard a (uT (now t) - uT tk) x :=
  fun _ e => (ribbon_diff h s (i := cal.cycle t) (by simp only [sub_self]; exact .zero)
    (e.radius.mono fun g => g.trans (by norm_num))).of_le (.of_forall (by omega))

end

def index : Hy (V 4 → ℤ) := fun x => cal.cycle (x 0)

def phaseAt : Hy (V 4 → V 4 → ℝ) := fun x y => y 0 - (index x : ℝ) * reel.T

omit [Annual] [Cal.DeviceOK] [Ribbon] in
lemma phase_open (x : Hy (V 4)) :
    Ev (∀ᶠ y in 𝓝 x, phaseAt x y ∈ Ioo (-(reel.span / 8)) (reel.T + reel.span / 8)) :=
  reel_valid.mono fun v =>
    ((continuous_apply 0).sub continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (v.phase_open _))

def weight : Hy (V 4 → V 4 → ℝ) := fun x y => reel.rise (phaseAt x y)

omit [Annual] [Ribbon] in
lemma weight_typed [Scale] [Fact Scale.Ok] (x : Hy (V 4)) :
    Typed 0 0 (weight x) x := by
  have hx : Lim (phaseAt x x) := cycle_delay (x 0)
  have e := (Warm.of_lim (x := phaseAt x x) hx.abs).typed (std_reel.map Roll.rise)
    (.of_forall (fun _ _ => reel.smooth_rise.contDiffAt))
  refine e.comp_centered ?_
  simp only [phaseAt, sub_sub_sub_cancel_right]
  exact Typed.id_sub.apply 0

omit [Cal.DeviceOK] [Ribbon] in
lemma paste_germ (x : Hy (V 4)) :
    Ev (paste =ᶠ[𝓝 x] reelField (index x - 1) +
      weight x • (reelField (index x) - reelField (index x - 1))) := by
  filter_upwards [phase_open x, reel_valid] with _ e v
  filter_upwards [e] with y hy
  funext k
  have g := v.trail_eq (fun i => reelField i y k) (index x) hy
  rw [phaseAt, add_sub_cancel] at g
  exact g

variable [Drum]

lemma paste_diff [Pasted] [DrumClean] [Scale]
    {tk : Hy Station} {x : Hy (V 4)} (h : Forecast tk (x 0))
    (hx : Ev (rad (sp x) ≤ 0.13293)) {a : Hy ℝ} (sa : Std YY a) :
    Jet (health+100) 0 a (U_d - uT tk) x := by
  let := h.alive.ok.fact
  have e : Ev (rad (sp x) ≤ 0.13294) := hx.mono fun g => g.trans (by norm_num)
  have cur := ribbon_diff h sa (i := index x) (by simp only [index, sub_self]; exact .zero) e
  have prev := ribbon_diff h sa (i := index x - 1) (by
    simp only [index, Int.cast_sub, Int.cast_one, sub_sub_cancel]; exact .rfl) e
  have s := std_health.map (· + 100)
  have j := ((weight_typed x).jet s).smul (cur.sub prev) s
  simp only [zero_add, Pi.sub_apply, sub_sub_sub_cancel_right] at j
  refine (prev.add j).congr ?_
  filter_upwards [paste_germ x, Pasted.eqn] with _ g d
  rw [d]
  filter_upwards [g] with y gy
  simp only [Pi.sub_apply, gy, Pi.add_apply]
  exact add_sub_right_comm ..

def credit : Hy (Fld → V 4 → Ambient) :=
  fun f => room bare f - room painted f

section
omit [Cal.DeviceOK]
omit [Drum] in
lemma now_ticket (t : Hy ℝ) : NearTicket (now t) :=
  BoothOK.ticket (Ribbon.printed _)

variable [DrumActual]

lemma actual_germ (x : Hy (V 4)) (f : Hy Fld) :
    Ev (env f =ᶠ[𝓝 x] room painted f + credit (uT (now (x 0)))) := by
  have w := BoothOK.ticket (cleanTicket tiny_baseReq)
  have scene : Ev (drumScene = reel.scene booth drumBias) := by
    have d : Ev (drumRoll = reel) := w.roll
    have s : Ev ((Scope.scene working).setup = booth) := w.setup
    filter_upwards [d, s] with i d' s'
    rw [drumScene, d', s']
  filter_upwards [DrumActual.env_scene, scene, reel_valid, phase_open x,
    span_eq, (now_ticket (x 0)).roll] with i g e v p hs r
  rw [g, e]
  have b : drumBias (index x) = reel.listen (Scope.u (now (x 0))) (index x) := by
    change biasT (now (x 0)) _ = _
    rw [biasT, r]
  filter_upwards [p] with y hy
  simp only [credit, room, painted, uT, Ground.curry_uncurry, Pi.add_apply, Pi.sub_apply,
    Ground.uncurry_apply, Scene.env]
  rw [v.env_add orthodox hs _ _ hy, v.env_add orthodox hs _ _ hy,
    v.env_add orthodox hs _ _ hy, b]
  simp only [Pi.zero_apply, bare, sub_zero, sub_smul]
  abel

lemma actual_cd (f : Hy Fld) : Ev (ContDiff ℝ ∞ (env f)) := by
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun x => ?_
  filter_upwards [actual_germ x f, painted_fixed.panel, bare_fixed.panel] with i e a b
  exact ((a.room _).add ((b.room _).sub (a.room _))).contDiffAt.congr_of_eventuallyEq e

omit [BoothOK] [Ribbon] in
lemma actual_state : Ev (∀ f, state f = (drumScene.state (Ground.curry f)).uncurry) := by
  filter_upwards [DrumActual.env_scene] with i e f
  have d : j2 f = (Ground.curry f).j2.uncurry := by simp
  unfold state
  rw [e, d]
  rfl

variable [Wiring.API] {f g : Hy Fld} {x : Hy (V 4)}

omit [Drum] [DrumActual] in
lemma credit_bound {k : Hy ℕ} (sk : Std YY k) :
    JetAt lim k 1 (credit (uT (now (x 0)))) x :=
  (bare_fixed.bound sk (now_ticket _).ready).sub
    (painted_fixed.bound sk (now_ticket _).ready)

lemma actual_bound {k : Hy ℕ} (sk : Std YY k) (hf : ReadyAt f x) :
    JetAt lim k 1 (env f) x :=
  ((painted_fixed.bound sk hf).add (credit_bound sk)).congr (actual_germ x f)

variable [Scale] [Fact Scale.Ok]

lemma actual_lip {a : Hy ℝ} (hf : ReadyAt f x) (hg : ReadyAt g x)
    (e : ∀ y : Hy (V 4), InEar x y → ‖j1 f y - j1 g y‖ ≲[sub] hh ^ a) :
    Typed 0 a (env f - env g) x := by
  refine (painted_fixed.lip_typed hf hg e).congr ?_
  filter_upwards [actual_germ x f, actual_germ x g] with i l r
  simpa only [add_sub_add_right_eq_sub] using l.sub r

lemma actual_reg {u : Hy (ℝ → Fld)}
    (hu : ∀ t : Hy ℝ, Lim t → ReadyAt (u t) x)
    (e : ∀ y : Hy (V 4), InEar x y → Regular (fun t => j1 (u t) y)) :
    Regular (fun t => env (u t) x) :=
  ((painted_fixed.regular hu e).add
    (.const ((credit_bound (x := x) (.const 0)).val.mono level_le_powb))).congr
    fun t _ => (actual_germ x (u t)).mono fun d => d.eq_of_nhds.symm

end

variable [DrumClean] [Wiring.API] [DrumActual]

lemma exact_calibration [Scale] {tk : Hy Station} {x : Hy (V 4)} (h : Forecast tk (x 0))
    {a : Hy ℝ} {m : Hy Fld} (s : Std YY a) (p : Ev (0 < a)) (e : Heard a m x) :
    Typed 0 (2*a) (env (uT tk + m) - envT tk - denvT tk m) x := by
  let := h.alive.ok.fact
  have n := now_ticket (x 0)
  have t := BoothOK.ticket (ribbon_clean h)
  have b := ribbon_heard (x := x) h (s.map (2 * ·))
  refine ((painted_fixed.taylor_typed t.ready e s p).add
    ((bare_fixed.lip_heard n.ready t.ready b).sub
      (painted_fixed.lip_heard n.ready t.ready b))).congr ?_
  filter_upwards [actual_germ x (uT tk + m), t.room_eq, t.dir_eq] with i g l r
  rw [l, r]
  filter_upwards [g] with y gy
  simp only [Pi.sub_apply, gy, credit, Pi.add_apply]
  abel

theorem forecast [Pasted] : DrumForecast where
  printed := Ribbon.printed
  adjacent := Ribbon.adjacent
  reference_diff h e := paste_diff h e
  env_exact h := exact_calibration h

omit [Cal.DeviceOK] in
theorem ok [DrumForecast] : DrumOK where
  accel_eq := by
    filter_upwards [DrumActual.accel_scene, actual_state] with i e g f
    rw [e, g]; rfl
  lin_eq := by
    filter_upwards [DrumActual.lin_scene, actual_state] with i e g f
    rw [e, g]; rfl
  env_cd := actual_cd
  env_lim _ hf := (actual_bound (.const 0) hf).val
  env_typed _ hf _ s := jet_of_lim (actual_bound s hf)
  env_lip a := letI := a.ok.fact; actual_lip
  env_reg a := letI := a.ok.fact; actual_reg
  reference a hx := by
    let := a.ok.fact
    have h := Forecast.current a
    have d := h.reference_diff hx (.const 1)
    have g := h.clean.atPoint (hx.mono fun r => r.trans (by norm_num))
    refine ⟨?_, g.firm.perturb (.const 1) (.of_forall one_pos) (d.of_le (.of_forall (by omega)))⟩
    simpa only [Pi.sub_apply, sub_add_cancel] using!
      (d.mono_cost (.of_forall zero_le_one)).add (g.field_jet.of_le (.of_forall (by omega)))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.install SmoothBranching.CPU.DrumProof.pasted
  SmoothBranching.CPU.DrumProof.installed SmoothBranching.CPU.DrumProof.ribbon
  SmoothBranching.CPU.DrumProof.forecast SmoothBranching.CPU.DrumProof.ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
