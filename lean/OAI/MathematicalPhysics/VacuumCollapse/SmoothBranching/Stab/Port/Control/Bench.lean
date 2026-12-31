module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Liaison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.PoolPairs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.World

/-!
# Completing the controller

Install a designed controller together with pulses. We construct
the macro responses `Pocket` and `Playback` by matching emissions and
readings to the controller rules; Hk–Hl, [V] I.

* Console hypotheses.
* Diamond and duty utilities.
* Pocket.
* Repeated pulses at individual nodes.
* Reconstruction.

Finally we reach the `PoolAPI`, `DeskAPI` etc. interfaces:

* `Receipt` after port PBH and direct kernel, choosing the base by
  the design theorem.
* Running at the laser desk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Bench

open Laser Stab.Ray Laser.Ray Laser.GlobalK EAlg Design Transport Ultra Set Filter
open scoped Topology ContDiff FastInstances

abbrev rig [Tracks] {e d} (b : Scope e d) (k : Kernel) : Rig :=
  ⟨e.farm, b.shell, b.O, d, b.responses, k, b.τ.γ, b.η⟩

/-- Working console data, including widths/devices but not actual twist,
forcing, etc. -/
class Console where
  env : Cal.Env
  dim : ℕ
  b : Scope env dim
  ker : Kernel
  N : ℕ
  K : Key
  knobs : Fin K.count → ℝ
  radius : ℝ
  tol : ℝ
  δ : Hy ℝ
  r : Hy ℝ
  box : Fin K.count → Hy Device

open Console
variable [Tracks] [Console]

@[reducible] local instance rigI : Rig := rig b ker

abbrev fleet := K.fleet
abbrev β := K.ω.sub
abbrev Index := Fin K.count
abbrev problem := Pulse b K b.responses ker

class Ready : Prop where
  zones : b.Zones
  macros : b.Macros
  period : b.shell.P = b.P
  slack : b.r < -b.η
  rig : OK
  pulses : PulseAPI b b.responses ker
  run : Installed b K N
  built : Built N fleet.node knobs radius tol
  time : Narrow β δ
  hangle : Narrow β r
  devices (i : Index) : Device.Design β (box i) (knobs i) r

variable [Ready]
open Bench.Ready

attribute [local instance] Ready.rig

/-! ## Diamond and duty utilities -/

variable {i : Index}

lemma geo : fleet.Core K.zone := run.core.geometry

abbrev width := 15*fleet.L

lemma fits : width < fleet.maxT :=
  mul_lt_mul_of_pos_right (by norm_num) geo.L_pos

lemma dia_rad {x : V 4} (hx : x ∈ fleet.diamond i width) :
    rad (sp x) < 1/4 := by
  have h := zones.heart_warm (run.diamond i (fleet.diamond_mono i fits.le hx)).1
  exact h.2.1.trans (by norm_num)

omit [Tracks] [Console] [Ready] in
lemma compact_rect (A B : ℝ) : IsCompact {y : V 4 | |y 0| ≤ A ∧ rad (sp y) ≤ B} := by
  simp only [abs_le]
  exact ((txCLE 3).symm.toHomeomorph.isCompact_preimage).mpr
    (isCompact_Icc.prod (isCompact_rad_le B))

lemma compact_hole (i : Index) : IsCompact (fleet.hole i) :=
  (compact_rect ..).image_of_continuousOn fun y hy =>
    (geo.chart_cd i (show |y 0| + 2 * rad (sp y) < 16*fleet.L by
      linarith only [hy.1, hy.2, geo.L_pos])).continuousAt.continuousWithinAt

lemma padding (i : Index) :
    ∃ W : Set (V 4), IsCompact W ∧ fleet.diamond i width ⊆ W ∧ W ⊆ b.heart := by
  let U := {y : V 4 | |y 0| + 2 * rad (sp y) ≤ width}
  have c : IsCompact U := (compact_rect width width).of_isClosed_subset
    (isClosed_le ((continuous_apply _).abs.add
      (continuous_const.mul (continuous_rad.comp (contDiff_sp (m := ∞)).continuous))) continuous_const)
    (by
      intro y hy
      change |y 0| + 2 * rad (sp y) ≤ width at hy
      constructor <;> linarith only [hy, rad_nonneg (sp y), abs_nonneg (y 0)])
  have h : U ⊆ dia fleet.maxT := fun _ hy => lt_of_le_of_lt hy fits
  refine ⟨_, c.image_of_continuousOn fun y hy =>
    (geo.chart_cd i (h hy)).continuousAt.continuousWithinAt, image_mono
    (fun y hy => show _ + _ ≤ width from le_of_lt (show |y 0| + 2 * rad (sp y) < width from hy)), ?_⟩
  exact fun _ hy => (run.diamond i (image_mono h hy)).1

lemma op : K.lc = b.lc := by
  unfold Key.lc Key.state
  rw [run.base, run.param]
  funext x
  simp only [Scope.lc, Ground.uncurry_apply, Ha.Scene.lc, Ha.Doctrine.lc, Ha.Doctrine.state,
    Ground.j2, Ground.j1, tx_sp]
  rfl

lemma venue (i : Index) : sky (fleet.node i) = fleet.sky i := by
  simp only [fleet, Fleet.sky, run.g]
  rfl

lemma label_mem : Ev (duty δ r ⊆ fleet.labels) :=
  duty_event time hangle (fleet.labels_open.mem_nhds geo.zero_label)

lemma receives (i : Index) : Ev (∀ l ∈ duty δ r, fleet.sky i l ∈ b.recv) := by
  obtain ⟨J, h⟩ := run.patch
  exact duty_event time hangle (mem_of_superset h.large fun _ hl => zones.O_recv (h.ordinary i hl))

omit [Tracks] [Ready] in
lemma clock_zero (i : Index) : fleet.clock i 0 = (fleet.node i).time :=
  Node.stamp_zero ..

lemma seam_lt (i : Index) {l : Label} (hl : l ∈ fleet.labels) :
    fleet.seam i .back < (fleet.sky i l).t := by
  simpa only [Half.sign, neg_one_mul, neg_pos, sub_neg] using (geo.seam_pass i .back hl).side

lemma edible {l : Label} (hl : l ∈ fleet.labels) {a}
    (hr : b.Reads a (fleet.sky i l)) : K.Edible i a.u.uncurry l := by
  rw [Key.Edible, run.g, run.base]
  exact hr.integrable _ (seam_lt i hl).le

lemma node_pos (i : Index) : 0 < (fleet.node i).time := by
  rw [← clock_zero]
  exact (run.framed.clocks_period _ _ (by simpa using geo.maxT_pos)).1

abbrev read (a : Song env.θ) (i : Index) (l : Label) :=
  b.read a (fleet.sky i l)

lemma offset [Node.Theory] {F : Hy Force} {a : Hy (Song env.θ)}
    (tone : Ev (Tone b F a)) (t : b.Tame β 1 a) (i : Index) :
    Offset β (read a i) := by
  have h : ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ (fleet.sky i) l ∧ fleet.sky i l ∈ b.O := by
    rw [← venue]
    exact cd_spot (built.ready.ready i).toAdmitted
  obtain ⟨c, m⟩ := h.self_of_nhds
  intro l hl
  exact ⟨(AllJetAt.of_near c hl).comp_left
    (t.sky (zones.O_recv m) (hl.map c.continuousAt)),
    fun _ => (tone.and (hl.ev h)).mono fun e =>
      (e.1.sky (zones.O_recv e.2.2)).cd.comp _ e.2.1⟩

section
open SmoothBranching.Extensions Ultra.Extensions
variable {τ : Hy ℝ} {Z : Hy (Desk → ℝ)} {p : Hy MeanFn} {F : Hy Force}

lemma regular (i : Index) {a : Hy (Song env.θ)}
    (tone : Ev (Tone b F a)) (t : b.Tame β 1 a) :
    BoundedOn β (fleet.diamond i width) a.u.uncurry := by
  obtain ⟨_, c, d, h⟩ := padding i
  constructor
  · intro x hx
    obtain ⟨_, m, n⟩ := c.exists_near (x := x) (hx.mono fun e => d e)
    exact t.field (h m) n
  · exact tone.mono fun e _ hx => (e.field (h (d hx))).cd
  · refine tone.mono fun e k => ?_
    obtain ⟨_, bnd⟩ := c.exists_bound_of_continuousOn (f := jnorm k _)
      (fun _ hx => ((e.field (h hx)).cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt)
    exact ⟨_, fun x hx => le_trans (le_abs_self _) (bnd x (d hx))⟩

/-- Matching the forcing on a diamond is enough. -/
lemma visit {H : Hy Force} {a : Hy (Song env.θ)} {f : Hy MeanFn}
    (tone : Ev (Tone b H a)) (t : b.Tame β 1 a)
    (emit : Emits β δ r Z) (pulse : problem i δ r τ Z p F)
    (eq : Ev (EqOn H.uncurry (f + F.uncurry) (fleet.diamond i width)))
    {T : ℝ} (hT : T ≤ width) :
    K.Visit i T δ r f a.u.uncurry p Z where
  regular := regular i tone t
  pole := pulse.pole
  emits := emit
  edible := by
    filter_upwards [tone, receives i, label_mem] with _ line m small l hl
    exact edible (small hl) (line.reads (m l hl))
  eqn := by
    filter_upwards [tone, pulse.cd, pulse.eqn, eq] with _ line cd force e x hx off
    have m := fleet.diamond_mono _ hT hx
    obtain ⟨heart, no⟩ := run.diamond i (fleet.diamond_mono _ fits.le m)
    have ki : sp x ∈ Ha.ki := (zones.heart_warm heart).2.1.le.trans (by norm_num)
    have s : x ∈ K.zone \ tip K i := ⟨run.heart heart, fun h => off h.2⟩
    rw [← force x s, ← add_assoc, ← Pi.add_apply, ← e m, ← line.resid heart ki no]
    change Distr.lapp K.lc _ _ = _ + Distr.lapp K.lc _ _
    rw [op]
    exact wave_add _ (line.field heart).cd (cd x s)

omit [Ready] in
lemma pulse_past (h : problem i δ r τ Z p F) : Ev (Past τ F) := by
  refine h.past.mono fun e t ht => funext fun y => ?_
  simpa only [Ground.uncurry_apply, sp_tx] using! (e (tx t y) ht).2

/-! ## Pocket -/

lemma locality [Sky.ReadAPI] {F : Force} {τ : ℝ} {l : Label}
    (h : RetForce F) (past : Past τ F)
    (hs : fleet.seam i .back ≤ τ)
    (hl : l ∈ fleet.labels) (hm : fleet.sky i l ∈ b.recv) :
    read (b.ret F) i l = K.readShort i (b.ret F).u.uncurry l := by
  have v := Sky.ReadAPI.past ((macros.ret h).reads hm) (seam_lt i hl).le
  have e := macros.ret_read_zero h past (zones.recv_past hm (seam_lt i hl).le) hs
  rw [Key.readShort, run.g, run.base]
  exact sub_eq_zero.mp ((Sky.ReadAPI.read_eq v).symm.trans e)

lemma read_zero {G : Hy Force} (tone : TameRet β G) (past : Ev (Past τ G)) (i : Index) :
    Ev (∀ l ∈ duty δ r, fleet.clock i l.1 ≤ τ → read (b.ret G) i l = 0) := by
  filter_upwards [tone.ret, past, receives i] with _ h p m l hl
  exact macros.ret_read_zero h p (m _ hl)

lemma ret_tone (h : TameRet β F) : Ev (Tone b F (b.ret F)) :=
  h.ret.mono fun e => tone (macros.ret e)

omit [Tracks] [Console] [Ready] in
lemma shift_zero (a : Sky) : a.shift 0 = a := by
  simp [Sky.shift, tx_zero_zero]

theorem pocket [Node.Theory] [Sky.ReadAPI] [Loop.API] (i : Index) :
    K.Pocket i δ r (box i) := by
  intro T hT h τ hh near f tf support van y offsetY zeroY
  have seam : fleet.seam i .back < (fleet.node i).time := by
    rw [← clock_zero]
    exact seam_lt i geo.zero_label
  have ht : Ev (fleet.seam i .back ≤ τ) := near.ev (le_mem_nhds seam)
  let G : Hy Force := wrap f
  obtain ⟨pr, tame⟩ := Tame.wrap_force tf (support.mono fun e x hx => by
    by_contra ne
    exact hx.not_ge (dia_rad (e ne)).le)
  have pg : Ev (Past τ G) := van.mono fun e t h => wrap_zero fun x he => e x (he.trans_le h)
  have tg : TameRet β G :=
    ⟨pr, ⟨_, (pg.and ht).mono fun e => e.1.mono e.2⟩, fun x _ => tame.jets x⟩

  have input : Offset β (y + read (b.ret G) i) :=
    fun _ hl => (offsetY _ hl).add (offset (ret_tone tg) (macros.ret_bound tg) i _ hl)
  obtain ⟨Z, emits, demand, causal⟩ := built.localPlay i time hangle (devices i) hh input
  have vanZ : Ev (∀ l ∈ duty δ r, fleet.clock i l.1 ≤ τ → Z l = 0) := by
    filter_upwards [causal, zeroY, label_mem, read_zero tg pg i] with _ c zero mem read0 l hl t
    refine c l hl fun x hx h => ?_
    have le := (geo.clock_mono i).monotoneOn (abs_lt.mp (geo.label_time (mem hx)))
      (abs_lt.mp (geo.label_time (mem hl))) h |>.trans t
    rw [Pi.add_apply, zero x hx le, read0 x hx le, add_zero]

  obtain ⟨p, F, q⟩ := pulses K N run i δ r τ time hangle near Z emits vanZ
  have past : Ev (Past τ (G+F)) := (pg.and (pulse_past q)).mono fun e => e.1.add e.2
  have t : TameRet β (G+F) :=
    ⟨(pr.and q.profile).mono fun e => profile_add e.1 e.2,
      ⟨_, (past.and ht).mono fun e => e.1.mono e.2⟩,
      fun x _ => (tame.jets x).add (q.tame.jets x)⟩
  have eq : Ev (EqOn (G+F).uncurry (f + F.uncurry) (fleet.diamond i width)) :=
    .of_forall fun [_] x hx => congrArg (· + F.uncurry x)
      (wrap_eq f ((dia_rad hx).trans (by norm_num)))
  have v := visit (ret_tone t) (macros.ret_bound t) emits q eq hT.2.le
  refine ⟨_, _, _, v, ?_, vanZ, ?_⟩
  · filter_upwards [past, t.ret, q.past] with _ pa ret zero x hx
    exact ⟨congrFun (macros.ret_zero ret pa _ hx).1 (sp x), (zero x hx).1⟩
  filter_upwards [demand, t.ret, past, ht, label_mem, receives i, q.readings, v.edible, v.pole.edible]
    with _ D ret pa hs mem recvs bill ed edp
  refine D.congr fun l hl => ?_
  dsimp only [Pi.add_apply]
  rw [venue, Key.readShort_add (ed _ hl) (edp _ hl),
    ← locality ret pa hs (mem hl) (recvs _ hl), add_assoc]
  have e := bill i l hl 0
  simp only [Nat.cast_zero, zero_mul, shift_zero, true_and, ↓reduceIte] at e
  simp only [map_add, read, Pi.add_apply]
  rw [add_assoc (b.read (b.ret G) _)]
  exact congrArg (fun s => y l + (b.read (b.ret G) (fleet.sky i l) + s)) e.symm

end

/-! ## Where one pulse can contribute -/

section

variable {x : V 4}

def Live (i : Index) (x : V 4) : Prop :=
  x ∈ fleet.hole i ∨ ∃ l, fleet.On i .out l x

def Direct (x : V 4) : Prop :=
  ∀ (j : Index) (k : ℤ), Live j (x - fleet.step k) → k = 0

def Alone (i : Index) (x : V 4) : Prop :=
  ∀ (j : Index) (k : ℤ), Live j (x - fleet.step k) → j = i ∧ k = 0

omit [Tracks] [Ready] in
lemma Alone.direct (h : Alone i x) : Direct x :=
  fun j k a => (h j k a).2

omit [Tracks] [Ready] in
lemma Alone.foreign (h : Alone i x) {j} (ne : j ≠ i) : ¬Live j x :=
  fun a => ne (h j 0 (by simpa)).1

lemma alone_dia (hx : x ∈ fleet.diamond i width) : Alone i x := by
  have d := fleet.diamond_mono i fits.le hx
  rintro j k (hole|⟨l, on⟩)
  · exact geo.diamond_unique (fleet.diamond_mono j geo.eight (geo.hole_diamond _ hole)) (by simpa)
  · exact geo.own on d

lemma alone_on (hx : x ∈ fleet.exterior) {l} (a : fleet.On i .out l x) : Alone i x := by
  rintro j k (hole|⟨l', on⟩)
  · exact (hx _ _ hole).elim
  · obtain ⟨e, u, -⟩ := geo.unique on a.echo
    exact ⟨e, u⟩

omit [Tracks] [Ready] in
lemma direct_off (hx : x ∈ fleet.exterior) (h : ∀ j k l, ¬fleet.Echo j k .out l x) :
    Direct x ∧ ∀ i, ¬Live i x := by
  have e (j k) : ¬Live j (x - fleet.step k) := by
    rintro (hole|⟨l, on⟩)
    · exact hx _ _ hole
    · exact h _ _ _ on
  exact ⟨fun j k a => (e j k a).elim, fun i => by simpa using e i 0⟩

/-- Pulse jump in the zone away from its hole. -/
def Patchwork (i : Index) (Z : Label → ℝ) (G : Force) : Prop :=
  ∀ x ∈ K.zone, x ∉ fleet.hole i → G.uncurry x = K.emission i Z x

omit [Tracks] [Ready] in
lemma Patchwork.off {Z G} (h : Patchwork i Z G) (m : x ∈ K.zone) (dead : ¬Live i x) :
    G.uncurry x = 0 := by
  rw [h _ m (fun a => dead (.inl a)), Key.emission, ite_eq_right]
  exact fun a => dead (.inr ⟨_, a⟩)

lemma patchwork {τ} {Z : Hy (Label → ℝ)} {p} {F : Hy Force}
    (h : problem i δ r τ Z p F) :
    Ev (Patchwork i Z F) := by
  filter_upwards [h.eqn, h.pole.support] with _ eq support y m out
  have e : p =ᶠ[𝓝 y] 0 := mem_of_superset ((compact_hole i).isClosed.isOpen_compl.mem_nhds out)
    (fun _ hy => by_contra fun ne => hy (support ne))
  rw [← eq y ⟨m, fun a => out a.1⟩]
  change _ = _ + Distr.lapp K.lc p y
  rw [Distr.lapp_congr e, Distr.lapp_zero, Pi.zero_apply, add_zero]

end

/-! ## Repeated pulse accounting -/

open Loop (Strip)

abbrev density (Z : Strip) (a : Bool) (l : Label) : ℝ := side a (Z l)

def capital (u : Loom) : Design.State := duo fun a => b.B (u.A (probe a))

def Band (z : ℂ) : Prop := ‖z⁻¹‖ < Real.exp (-b.r*fleet.P)

lemma rate : b.r ≤ 0 := by
  have g : 0 < b.τ.γ := OK.gamma
  have h : 4*b.τ.γ < b.η := OK.rate
  linarith only [g, h, slack]

/-- Current account. A pulse at node i with Z, jump `u.A`, and poles p.
We first record the single-pulse identities; the loom includes all repeats. -/
structure Account (i : Index) (z : ℂ) (J : Set Label)
    (Z : Strip) (u : Loom) (p : Bool → MeanFn) : Prop where
  laws : Loom.Laws fleet.P z u
  late : Late 0 u.H
  tile : u = pulse fleet.P z u.A
  credit : credit (fleet.node i) Z = capital u
  patch (a) : Patchwork i (density Z a) (u.A (probe a))
  price (j) {l} (hl : l ∈ J) (k : ℕ) (a) :
    let c := (fleet.sky j l).shift (k*fleet.P)
    side a (knock (fleet.node i) Z c) =
      b.read (b.ret (u.A (probe a))) c + if j = i ∧ k = 0 then K.readShort i (p a) l else 0

omit [Ready] in
lemma look_probe (c : Sky) (x : Design.State) (a : Bool) :
    side a (look (Rig.R.C c) x) = b.read (b.mode (view (probe a) x)) c := by
  rw [← part_probe, part_look]
  exact b.C_dot ..

omit [Tracks] [Ready] in
lemma mic_probe (c : Sky) (u : Cx (Song env.θ)) (a : Bool) :
    side a (mic b c u) = b.read (u (probe a)) c := by
  cases a <;> rfl

lemma period_eq (k : ℕ) :
    Design.period (k*N) = k*fleet.P := by
  change ((k*N:ℕ):ℝ) * b.shell.P = _ * K.fleet.P
  rw [Nat.cast_mul, mul_assoc, Ready.period, run.period]

namespace Account
variable {z : ℂ} {J : Set Label} {Z : Strip} {u : Loom} {p : Bool → MeanFn}
variable (h : Account i z J Z u p) {j : Index} {l : Label}

include h

lemma direct {x : V 4} (hx : x ∈ K.zone) (d : Direct x) (w : ℂ) :
    (u.total w).uncurry x = (u.A w).uncurry x := by
  calc
    _ = ((pulse fleet.P z u.A).total w).uncurry x :=
      congrArg (fun v : Loom => (v.total w).uncurry x) h.tile
    _ = _ := by
      obtain ⟨_, e⟩ := h.laws.early
      refine pulse_unique geo.P_pos (h.laws.lateA h.late) (h.laws.earlyA e) x ?_ _ _
      intro k ne v
      rw [add_comm, Cx.formula, Ground.uncurry_apply]
      have m := geo.perD hx k
      have dead : ¬Live i (x + fleet.step k) :=
        fun a => neg_ne_zero.mpr ne (d i (-k) (by simpa))
      change v.re • (u.A (probe false)).uncurry (x + fleet.step k) -
        v.im • (u.A (probe true)).uncurry (x + fleet.step k) = 0
      rw [(h.patch _).off m dead, (h.patch _).off m dead, smul_zero, smul_zero, sub_zero]

lemma delayed (hl : l ∈ J) (k : ℕ) :
    let c := (fleet.sky j l).shift ((k+1)*fleet.P)
    fee (fleet.node i) Z c = mic b c (Cx.map b.green u.A) := by
  have price := h.price j hl (k+1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, and_false, ↓reduceIte, add_zero] at price
  refine side_ext (fun a => ?_)
  rw [fee, h.credit, map_sub, price, look_probe, capital, view_duo, mic_probe, Cx.map_apply,
    ← Pi.sub_apply, ← map_sub, ← macros.ret_green (h.laws.brief _), sub_sub_cancel]

lemma echoes_eq (hl : l ∈ J) (m : fleet.sky j l ∈ b.recv) (hz : Band z) :
    echoes N z⁻¹ (fleet.node i) Z (fleet.sky j l) =
      mic b (fleet.sky j l) (Cx.map b.green u.J) := by
  simp_rw [echoes, period_eq, Nat.cast_add, Nat.cast_one, h.delayed hl]
  exact (h.laws.repeats macros m run.period rate hz zones.recv).limUnder_eq

/-- Invoice at receiver j: all repeats and short reading. -/
lemma bill (hl : l ∈ J) (sm : l ∈ fleet.labels) (m : fleet.sky j l ∈ b.recv)
    (hz : Band z) (a : Bool) :
    side a (invoice N z⁻¹ (fleet.node i) Z (fleet.sky j l)) =
      read (weave b u (probe a)) j l + if i = j then K.readShort i (p a) l else 0 := by
  have price := h.price j hl 0 a
  simp only [Nat.cast_zero, zero_mul, and_true, shift_zero] at price
  have t : (fleet.sky j l).t ≤ 0 + fleet.P := by
    rw [zero_add]
    exact (run.framed.clocks_period _ _ (geo.label_time sm)).2.le
  rw [invoice, h.echoes_eq hl m hz, map_add, price, read, ← mic_probe, weave,
    map_add, h.laws.ret_current macros m h.late t, map_add, add_right_comm]
  simp only [mic_probe, Cx.map_apply, eq_comm (a := j) (b := i)]

end Account

/-! ## Producing the repeated pulse -/

structure Twister (z : Hy ℂ) : Prop where
  nz : Ev (z ≠ 0)
  band : Ev (Band z)
  fin : ‖z‖ ≲ 1

omit [Tracks] [Ready] in
lemma Twister.inv {z : Hy ℂ} (h : Twister z) : ‖z⁻¹‖ ≲ 1 :=
  bound_one_iff.mpr ⟨_, h.band.mono fun e => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact le_of_lt e⟩

def start (i : Index) : Hy ℝ := fleet.clock i (-δ) - δ

lemma near_start (i : Index) : Near (𝓝 (fleet.node i).time) (start i) := by
  have h := (narrow_near time).neg
  rw [neg_zero] at h
  simpa only [clock_zero, sub_zero, start] using
    (h.map (geo.clock_cd i _ (by simpa using geo.maxT_pos)).continuousAt).sub (narrow_near time)

lemma single (i : Index) {Z} (emit : Emits β δ r Z) :
    ∃ p F, problem i δ r (start i) Z p F := by
  apply pulses K N run i δ r (start i) time hangle (near_start i) Z emit
  filter_upwards [time.pos, (narrow_near time).ev (gt_mem_nhds geo.maxT_pos), label_mem]
    with _ pos small mem l hl he
  apply False.elim
  exact he.not_gt ((sub_lt_self _ pos).trans_le ((geo.clock_mono i).monotoneOn
    (abs_lt.mp (by rwa [abs_neg, abs_of_pos pos])) (abs_lt.mp (geo.label_time (mem hl)))
    (abs_le.mp hl.1).1))

def spool (F : Bool → Force) : Wire := Cx.pair (F false) (F true)

omit [Tracks] [Console] [Ready] in
lemma spool_probe (F : Bool → Force) (a) : spool F (probe a) = F a := by
  cases a
  · exact Cx.pair_re ..
  · exact Cx.pair_im ..

omit [Tracks] [Ready] in
lemma rates {w : Hy ℂ} (hw : ‖w‖ ≲ 1) : w.re ≲[β] 1 ∧ w.im ≲[β] 1 := by
  obtain ⟨C, h⟩ := bound_one_iff.mp hw
  simp only [abs_norm] at h
  exact ⟨β.of_bound (bound_one_iff.mpr ⟨C, h.mono fun e => w.abs_re_le_norm.trans e⟩),
    β.of_bound (bound_one_iff.mpr ⟨C, h.mono fun e => w.abs_im_le_norm.trans e⟩)⟩

lemma spool_pulse {F : Hy (Bool → Force)} {p : Hy (Bool → MeanFn)} {Z : Hy Strip}
    (q : ∀ a, problem i δ r (start i) (density Z a) (p a) (F a)) :
    Transport.Local β (spool F) ∧ Ev (Late 0 (spool F)) ∧ ∃ t, Ev (Early t (spool F)) := by
  obtain ⟨s, h⟩ := (q false).upper
  obtain ⟨t, g⟩ := (q true).upper
  refine ⟨⟨?_, ?_⟩, ?_, max s t, ?_⟩
  · filter_upwards [(q false).profile, (q true).profile] with _ a b w
    rw [spool, Cx.pair_apply, sub_eq_add_neg, ← neg_smul]
    exact profile_add (profile_smul a _) (profile_smul b _)
  · intro w x hw _
    simpa only [mul_one] using!
      ((q false).tame.jets x |>.const_smul (rates hw).1).sub
        ((q true).tame.jets x |>.const_smul (rates hw).2)
  · filter_upwards [pulse_past (q false), pulse_past (q true),
      (near_start i).ev (le_mem_nhds (node_pos i))] with _ a b pos w t ht
    simp [spool, Cx.pair_apply, a t (ht.trans pos), b t (ht.trans pos)]
  · filter_upwards [h, g] with _ a b w t ht
    simp [spool, Cx.pair_apply, a t ((le_max_left ..).trans ht), b t ((le_max_right ..).trans ht)]

structure Reel (i : Index) (z : Hy ℂ) (Z : Hy Strip) (u : Hy Loom) (p : Hy (Bool → MeanFn)) :
    Prop where
  card : Loom.Card β fleet.P z u
  account : Ev (Account i z (duty δ r) Z u p)
  emits (a) : Emits β δ r (density Z a)
  jump (a) : problem i δ r (start i) (density Z a) (p a) (u.A (probe a))

lemma record {z : Hy ℂ} (tz : Twister z) (i : Index)
    {Z : Hy Strip} (emit : ∀ a, Emits β δ r (density Z a)) :
    ∃ u p, Reel i z Z u p := by
  choose p₀ F₀ q using fun a => single i (emit a)
  let F : Hy (Bool → Force) := fun a => F₀ a
  let p : Hy (Bool → MeanFn) := fun a => p₀ a
  obtain ⟨locality, late, t, early⟩ := spool_pulse (F := F) (p := p) q
  let u : Hy Loom := pulse fleet.P z (spool F)
  have jump (a) : problem i δ r (start i) (density Z a) (p a) (u.A (probe a)) := by
    change problem _ _ _ _ _ _ (spool F (probe a))
    simp only [spool_probe]
    exact q a
  have card := pulseCard geo.P_pos locality late early tz.fin tz.inv tz.nz
  refine ⟨u, p, card, ?_, emit, jump⟩
  filter_upwards [card.laws, late,
    eventually_all.mpr fun a => patchwork (jump a),
    eventually_all.mpr fun a => (jump a).unstable,
    eventually_all.mpr fun a => (jump a).readings] with _ laws hl patch money bill
  refine ⟨laws, pulse_late geo.P_pos hl _, rfl, ?_, patch, ?_⟩
  · rw [credit, venue]
    exact congrArg duo (funext fun a => (money a).symm)
  · intro j l hl k a
    dsimp only
    rw [knock, venue, side_pack]
    exact (bill a j l hl k).symm

/-! ## Reconstruction -/

abbrev rep := b.s.rep N

abbrev Duo := Design.State

abbrev Stereo := Cx (Song env.θ)

/-- Mode in probes. -/
def project (x : Duo) : Cx (V dim) := Cx.ofLinear
  { toFun := fun w => view w x
    map_add' := fun v w => funext fun j => congrArg Complex.re (add_mul v w (x j))
    map_smul' := fun c w => funext fun j => by
      change (c • w * x j).re = c • (w * x j).re
      rw [smul_mul_assoc, Complex.real_smul, Complex.re_ofReal_mul]
      rfl }

/-- Total song. -/
def total (x : Duo) (v : Loom) (u : Index → Loom) : Stereo :=
  weave b v + Cx.map b.mode (project x) + ∑ i, weave b (u i)

/-- Total force. -/
def force (v : Loom) (u : Index → Loom) : Wire :=
  v.total + ∑ i, (u i).total

/-- External real offsets. -/
abbrev Lines := Bool → Index → Label → ℝ

/-- Feed the controller anticipating the external weave. -/
def feed (y : Lines) (v : Loom) (i : Index) : Strip :=
  fun l => Design.pack fun a => y a i l + read (weave b v (probe a)) i l

section Accounting
variable [UIdx]

structure Mix (z : ℂ) (h : ℝ) (y : Lines) (Z : Index → Strip)
    (p : Index → Bool → MeanFn) (x : Duo) (v : Loom) (u : Index → Loom) : Prop where
  band : Band z
  ext : Loom.Laws fleet.P z v
  cell (i : Index) : Account i z (duty δ r) (Z i) (u i) (p i)
  loop : Air N z⁻¹ fleet.node (fun i => box i) h δ r (feed y v) (capital v) Z x

namespace Mix
variable {z : ℂ} {h : ℝ} {y : Lines} {Z : Index → Strip}
    {p : Index → Bool → MeanFn} {x : Duo} {v : Loom} {u : Index → Loom}
    (m : Mix z h y Z p x v u)
include m

omit [Ready] in
lemma balance (a : Bool) :
    project x (probe a*z) =
      (b.A^N) (project x (probe a)) + (b.A^N) (b.B (v.A (probe a))) +
      ∑ i, (b.A^N) (b.B ((u i).A (probe a))) := by
  have e := m.loop.ledger
  simp_rw [fun i => (m.cell i).credit, carry_apply] at e
  replace e := congrArg (z • ·) e
  rw [smul_smul, mul_inv_cancel₀ m.ext.nz, one_smul] at e
  replace e := congrArg (view (probe a)) e
  rw [view_smul, view_act] at e
  simpa only [map_add, map_sum, capital, view_duo] using! e

omit m [Ready] [Tracks] [Console] [UIdx] in
lemma by_probes {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Cx E) (L : E →ₗ[ℝ] E) (z : ℂ)
    (h : ∀ a, L (s (probe a)) = s (probe a*z)) :
    Cx.map L s = z • s := Cx.ext_pair (h false) (h true)

lemma monodromy :
    Cx.map (Song.shift b.P N) (total x v u) = z • total x v u := by
  apply by_probes
  intro a
  have g (w : Loom) (l : Loom.Laws fleet.P z w) :=
    l.defect macros rate m.band.le run.period (probe a)
  simp only [total, Cx.add_apply, Cx.map_apply, Cx.sum_apply, map_add, map_sum]
  rw [m.balance, macros.mode_shift, g v m.ext, zpow_natCast]
  simp_rw [fun i => g _ (m.cell i).laws, Finset.sum_add_distrib, map_add, map_sum]
  abel

omit [Ready] in
lemma force_shift :
    move fleet.P (force v u) = z • force v u := by
  rw [force, map_add, m.ext.twist, map_sum]
  simp_rw [fun i => (m.cell i).laws.twist, smul_add, Finset.smul_sum]

lemma demands (i : Index) (small : duty δ r ⊆ fleet.labels)
    (recv : ∀ l ∈ duty δ r, fleet.sky i l ∈ b.recv) (a) :
    Device.Demands (box i) h δ r (density (Z i) a)
      (y a i + read (total x v u (probe a)) i + K.readShort i (p i a)) := by
  refine ((m.loop.sends i).demand a).congr (fun l hl => ?_)
  dsimp only [forecast, feed, Pi.add_apply]
  rw [venue, map_add, map_sum, map_add, side_pack, look_probe]
  simp only [fun j => (m.cell j).bill hl (small hl) (recv l hl) m.band a,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    read, total, Cx.add_apply, Cx.map_apply, Cx.sum_apply, map_add, map_sum,
    Pi.add_apply, Finset.sum_apply]
  simp only [add_assoc]
  rfl

variable {loc : V 4} (a : Bool)

lemma direct (hx : loc ∈ K.zone) (d : Direct loc) :
    (force v u (probe a)).uncurry loc = (v.total (probe a)).uncurry loc +
      ∑ j, ((u j).A (probe a)).uncurry loc := by
  simp_rw [← fun j => (m.cell j).direct hx d]
  simp only [Ground.uncurry_apply, force, Cx.add_apply, Cx.sum_apply, Pi.add_apply, Finset.sum_apply]

lemma alone (hx : loc ∈ K.zone) (s : Alone i loc) :
    (force v u (probe a)).uncurry loc = (v.total (probe a)).uncurry loc +
      ((u i).A (probe a)).uncurry loc := by
  rw [m.direct _ hx s.direct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun j _ ne => ((m.cell j).patch a).off hx (s.foreign ne)

lemma ray (hx : loc ∈ K.zone ∩ fleet.exterior) {l} (on : fleet.On i .out l loc) :
    (force v u (probe a)).uncurry loc - (v.total (probe a)).uncurry loc =
      K.emission i (density (Z i) a) loc := by
  rw [m.alone _ hx.1 (alone_on hx.2 on), add_sub_cancel_left]
  exact (m.cell i).patch _ loc hx.1 (by simpa using hx.2 i 0)

lemma off (hx : loc ∈ K.zone ∩ fleet.exterior) (h : ∀ j k l, ¬fleet.Echo j k .out l loc) :
    (force v u (probe a)).uncurry loc = (v.total (probe a)).uncurry loc := by
  obtain ⟨d, w⟩ := direct_off hx.2 h
  rw [m.direct _ hx.1 d, Finset.sum_eq_zero, add_zero]
  exact fun j _ => ((m.cell j).patch a).off hx.1 (w j)

end Mix

end Accounting

/-! ## Budgets -/

omit [Ready] in
lemma project_bound {x : Hy Duo} (hx : ‖x‖ ≲[β] 1) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    ‖project x w‖ ≲[β] 1 := by
  have le : Ev (‖project x w‖ ≤ ‖w‖ * ‖x‖) := by
    refine .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_))
    exact (Complex.abs_re_le_norm (w * x j)).trans
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm ..) (norm_nonneg _)))
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans ?_
  simpa only [one_mul] using (β.of_bound hw).mul hx

variable {z : Hy ℂ} {h : Hy ℝ} {y : Hy Lines} {v : Hy Loom}

lemma capital_bound (c : Loom.Card β fleet.P z v) : ‖capital v‖ ≲[β] 1 := by
  let s : Hy (Bool → V dim) := fun a => b.B (v.A (probe a))
  have hs (a) : ‖s a‖ ≲[β] 1 := macros.B_bound (c.brief (.const _))
  have le : Ev (‖capital v‖ ≤ ‖s false‖ + ‖s true‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add (norm_le_pi_norm (s false) j) (norm_le_pi_norm (s true) j)))
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans ((hs _).add (hs _))

section
variable [StateAPI] [Sky.ReadAPI]

lemma music (tz : Twister z) (c : Loom.Card β fleet.P z v) :
    Music b β v.total (weave b v) :=
  c.music macros rate (tz.band.mono fun e => le_of_lt e)

lemma feed_setup [Node.Theory] (ty : ∀ a i, Offset β (y a i))
    (tz : Twister z) (c : Loom.Card β fleet.P z v) (i) :
    Setup β (feed y v i) := by
  intro l hl
  have part (a : Bool) := (ty a i l hl).add
    (offset ((music tz c).tone.mono fun e => e (probe a))
      ((music tz c).tame (.const _)) i l hl)
  exact ((part false).prodMk (part true)).map Complex.equivRealProdCLM.symm.toContinuousLinearMap

end

/-! ## Broadcast on the repeated show -/

omit [Ready] in
lemma current {F s} (t : Tone b F s) : s.force = F := by
  rw [Song.force, t.drive]
  rfl

omit [Ready] in
lemma final_shift {F s} (t : Tone b F s) :
    Song.shift rep.P 1 s = Song.shift b.P N s := by
  have e : ((1:ℤ):ℝ)*rep.P = ((N:ℤ):ℝ)*b.P := by
    rw [Int.cast_one, one_mul, Int.cast_natCast]
    rfl
  refine Song.ext (Drive.ext (funext fun u => congrArg (fun d => s.force (u+d)) e) ?_ rfl)
    (Body.ext (funext fun u => congrArg (fun d => s.u (u+d)) e)
      (funext fun u => congrArg (fun d => s.slots (u+d)) e))
  funext k
  change s.drive.tape (k+1) = s.drive.tape (k+N)
  rw [t.drive]
  rfl

lemma final_tone {F s} (t : Tone b F s) :
    rep.Plays s ∧ rep.slice 0 s = b.τ.slice 0 s := by
  apply macros.rep run.pos t.plays
  · rw [Song.tape, t.drive]; rfl
  · rw [Song.rates, t.drive]; rfl

omit [Ready] in
lemma final_twined {F : Hy Wire} {s : Hy Stereo}
    (a : Music b β F s) (shift : Ev (move fleet.P F = z • F)) :
    K.Twined z (Cx.map (Drive.force.comp Song.drive) s) := by
  have eq : Ev (Cx.map (Drive.force.comp Song.drive) s = F) :=
    a.tone.mono fun e => Cx.ext fun w => current (e w)
  refine ⟨?_, ?_, fun w x hw hx => (a.input.jets w x hw hx).congr ?_⟩
  · exact (eq.and a.input.now).mono fun e => e.1.symm ▸ e.2
  · filter_upwards [eq, shift] with _ e move
    rw [e]
    exact fun w t => congrArg (fun f : Wire => f w t) move
  · exact eq.mono fun e => by rw [e]

variable {Z : Hy (Index → Strip)} {p : Hy (Index → Bool → MeanFn)} {x : Hy Duo}
    {u : Hy (Index → Loom)}

lemma channel (a : Bool)
    (live : Ev (Mix z h y Z p x v u))
    (play : Music b β (force v u) (total x v u))
    (recorded : ∀ i, Reel i z (Z i) (u i) (p i)) :
    K.Channel rep δ r box h (v.total (probe a)) (fun i => y a i)
      (total x v u (probe a)) (fun i => p i a) (fun i => density (Z i) a) where
  visit i := by
    refine visit (play.tone.mono fun g => g (probe a)) (play.tame (.const _))
      ((recorded i).emits a) ((recorded i).jump a) ?_ le_rfl
    exact live.mono fun m loc hx => m.alone a (geo.diamond i
      (fleet.diamond_mono i fits.le hx)) (alone_dia hx)
  reads i := by
    filter_upwards [play.tone, receives i] with _ t recv l hl
    rw [run.g]
    exact (t (probe a)).reads (recv l hl)
  demand i := by
    filter_upwards [live, label_mem, receives i] with _ m sm recv
    exact m.demands i sm recv a
  force_on i := by
    filter_upwards [live, play.tone] with _ m t loc hx l on
    rw [current (t _)]
    exact m.ray a hx on
  force_off := by
    filter_upwards [live, play.tone] with _ m t loc hx off
    rw [current (t _)]
    exact m.off a hx off

variable [StateAPI] [Sky.ReadAPI]

lemma broadcast
    (live : Ev (Mix z h y Z p x v u))
    (tz : Twister z) (c : Loom.Card β fleet.P z v)
    (recorded : ∀ i, Reel i z (Z i) (u i) (p i))
    (tx : ‖x‖ ≲[β] 1) :
    K.Broadcast rep δ r box z h v.total (fun a i => y a i)
      (total x v u) (fun a i => p i a) (fun a i => density (Z i) a) := by
  have play : Music b β (force v u) (total x v u) := by
    have l := (music tz c).add (Music.mode macros (project_bound tx))
    simp only [add_zero] at l
    exact l.add_sum Finset.univ fun i => music tz (recorded i).card
  exact {
    shift := (live.and play.tone).mono fun e =>
      by rw [← e.1.monodromy]; exact Cx.ext fun w => final_shift (e.2 w)
    plays := play.tone.mono fun t w => (final_tone (t w)).1
    drive := play.tone.mono fun t w => by rw [current (t w), (t w).drive]
    slices := fun w hw => (play.tame hw).slice.congr
      (play.tone.mono fun t => (final_tone (t w)).2.symm)
    force := final_twined play (live.mono fun e => e.force_shift)
    channel := fun a => channel a live play recorded
  }

variable [Node.Theory] [Loop.API]

theorem playback (tz : Twister z)
    (hh : Ev (|h| ≤ 8)) (test : Ev ((z⁻¹, h^4) ∈ tests N radius)) :
    K.Playback rep δ r box z h := by
  intro F good lines cost
  let v : Hy Loom := external fleet.P z F
  have c : Loom.Card β fleet.P z v :=
    externalCard ⟨good.profile, good.jets⟩ geo.P_pos tz.fin tz.nz
      (good.shift.mono fun e => Cx.ext fun w => funext (e w))
  let y : Hy Lines := fun a i => lines a i
  obtain ⟨Z, x, loop, tx, tame⟩ := built.air time hangle devices hh test
    (feed_setup (y := y) cost tz c) (capital_bound c)
  have emits (i a) : Emits β δ r (density (Z i) a) :=
    packet_emits (tame i) (loop.mono fun e => (e.sends i).toPacket) a
  choose u p deal using fun i => record tz i (emits i)
  have live : Ev (Mix z h y Z (fun i => p i) x v (fun i => u i)) := by
    filter_upwards [tz.band, c.laws, eventually_all.mpr (fun i => (deal i).account), loop]
      with _ band laws cells runs
    exact ⟨band, laws, cells, runs⟩
  have out := broadcast live tz c deal tx
  simp only [v, total_external] at out
  exact ⟨_, _, _, out⟩

theorem pinned {R : ℝ} (hR : radius ≤ R)
    (pin : Ev (h ∈ Icc (0 : ℝ) 1 ∧
      ‖z‖ ∈ Icc (Real.exp (-2*rep.γ*rep.P)) R ∧
      (h = 1 ∨ ‖z‖ = R))) :
    K.Playback rep δ r box z h := by
  have e : growth (2 * Rig.γ) N = Real.exp (2*b.τ.γ*fleet.P) := by
    rw [growth, Design.period]
    change Real.exp (_ * (_ * b.shell.P)) = Real.exp (_ * K.fleet.P)
    rw [Ready.period, run.period]
    rfl
  have d : Ev (Disk N z⁻¹) := by
    refine pin.mono fun a => ?_
    rw [Disk, norm_inv, e]
    have lt := inv_anti₀ (Real.exp_pos _) a.2.1.1
    rw [← Real.exp_neg, neg_mul, neg_mul, neg_neg] at lt
    change _ ≤ Real.exp (_ * K.fleet.P)
    rw [run.period]
    exact lt
  apply playback
  · refine ⟨pin.mono fun a => norm_pos_iff.mp ((Real.exp_pos _).trans_le a.2.1.1),
      d.mono fun lt => lt.trans_lt ?_,
      bound_one_iff.mpr ⟨R, pin.mono fun a => by rw [abs_norm]; exact a.2.1.2⟩⟩
    rw [e, Real.exp_lt_exp]
    apply mul_lt_mul_of_pos_right _ geo.P_pos
    have g : 0 < b.τ.γ := OK.gamma
    have r : 4*b.τ.γ < b.η := OK.rate
    linarith only [g, r, slack]
  · refine pin.mono fun a => ?_
    rw [abs_of_nonneg a.1.1]
    exact a.1.2.trans (by norm_num)
  · filter_upwards [d, pin] with _ disk a
    refine ⟨⟨disk, pow_nonneg a.1.1 _, pow_le_one₀ a.1.1 a.1.2⟩, ?_⟩
    change h^4 = 1 ∨ ‖z⁻¹‖ ≤ radius⁻¹
    rcases a.2.2 with gain|bd
    · simp [gain]
    · right
      rw [norm_inv, bd]
      exact inv_anti₀ (zero_lt_one.trans_le built.radius) hR

end Bench
end

open Cal Laser Set Filter Design Geometry
open scoped Topology ContDiff

/-! ## Qualifications at a base -/

variable [Tracks] [Stage] {e : Env} {d n : ℕ} {b : Scope e d}

structure Qualification (b : Scope e d) (ker : Kernel) (N : ℕ) (ε : ℝ)
    (s : Show e.θ) (g : Fin n → ℝ) (pool : Set (Fin n → Node)) (r : ℝ) : Prop where
  ok : b.OK
  repeatShow : s = b.s.rep N
  rig : @Design.OK (Bench.rig b ker)
  pulse : PulseAPI b b.responses ker
  openPool : IsOpen pool
  nonempty : pool.Nonempty
  built {a} : a ∈ pool → letI := Bench.rig b ker; Built N a g r ε
  tuple {a} : a ∈ pool → PortTuple e s a
  pair {a} : a ∈ pool → ∀ (i j : Fin n) (k l : ℤ),
    let x := (a i).event + tx (k * s.P) 0
    let y := (a j).event + tx (l * s.P) 0
    x 0 < y 0 → s.site.shell.sheet.Pair s.site.shell.fi Sector.R 1 x y

class Receipt [Requested] [Base] : Prop where
  spec {e : Env} : Requested.valid e → ∃ (d : ℕ) (b : Scope e d), ∃ ker N ε,
    Qualification b ker N ε (Base.show0 e) (Base.gain e) (Base.pool e) (Base.radius e)

omit [Tracks] [Stage] in
theorem exists_base : Nonempty Base :=
  ⟨default, default, default, default, default⟩

@[instance_reducible]
def makeBase [Requested] : Base :=
  letI := exists_base
  Classical.epsilon (@Receipt _ _ _)

variable [SiteCore] [SiteData] [StoryAPI]

private theorem per (ok : b.OK) : b.shell.P = b.P :=
  ok.render.bare.story.period.symm

section Selection

variable [HeaderFace] [GeometryAPI]

private theorem hall (ok : b.OK) : Hall e.farm (cap false) b.shell b.O := by
  have head := ok.render.bare.good.header
  have Z := ok.geom
  have C {z} (h : z ∈ b.O) := h.2.sight.tube
  refine {
    head := head, isOpen := Z.O.isOpen, beam := fun h => h.2
    of_beam := fun h p => ⟨h.1, p⟩
    tube := ?_
    smooth := ?_
    avoids := ?_
    shift := ?_
  }
  · intro z hz
    have t : Tendsto (fun x : ℝ => (x • z.1, z.2)) (𝓝 1) (𝓝 z) := by
      simpa only [Pi.smul_apply', id_eq, one_smul] using
        (continuous_id.smul (continuous_const (y := z.1)) |>.prodMk
          (continuous_const (y := z.2))).tendsto (1:ℝ)
    obtain ⟨x, hx, m⟩ := (frequently_gt_nhds (1:ℝ) |>.and_eventually
      (t.eventually (Z.O.isOpen.eventually_mem hz))).exists
    apply lt_of_le_of_ne (C hz)
    intro eq
    have a : rad (sp (x • z.1)) ≤ _ := C m
    rw [sp_smul, rad_smul, abs_of_pos (one_pos.trans hx), eq] at a
    exact (lt_mul_of_one_lt_left head.farm.rho_pos hx).not_ge a
  · intro z hz
    have w : z.1 ∈ b.warm := Z.heart_warm (Z.inside_heart (Z.O_recv hz).1)
    have reg := head.setting.setup.reg z.1 ⟨trivial, rad_nonneg _, (C hz).trans
      (head.farm.rho_lt.le.trans (by norm_num [Sector.R]))⟩
    exact w.2.2.1.and reg.sliced_near
  · intro z d p y hz _ inc
    have np : p ≠ 0 := by intro ep; simpa [ep] using inc.unit
    obtain ⟨same, h⟩ := Z.patch_agree (z := (z.1, p)) hz.1 np inc.through
    rw [same] at h
    simpa only [Sky.atTime, Sky.phase, Sky.t, Sky.ofPhase, inc.pos, tx_sp] using h
  · intro z k
    rw [per ok]
    exact ⟨fun h => by
      simpa only [← sky_shift_add, Int.cast_neg, neg_mul, add_neg_cancel, sky_shift_zero]
        using Z.O.shift h (-k), fun h => Z.O.shift h k⟩

variable [Lor.PathCalc] [Sheet.ArenaAPI] [Sheet.BasinAPI] [Node.Theory]
  [BeamAPI] [Sheet.LabelAPI]

private theorem tuple (ok : b.OK) {a : Fin n → Node} {N : ℕ} (pos : 0 < N)
    (long : sightCost e.farm (cap false) b.shell ≤ N * b.shell.P)
    (h : GroupReady b.shell b.O N a) :
    PortTuple e (b.s.rep N) a := by
  have room := hall ok
  have head : Header e.farm (cap false) (b.shell.rep N) :=
    (ok.render.rep pos).bare.good.header
  have ho (i) := (h.ready i).mem
  have beam (i) : Beam e.farm (b.shell.rep N) (a i).event (a i).p :=
    beam_rep.mpr (ho i).2
  have ci (i) := room.clear N (h.later i i)
  have cost : sightCost e.farm (cap false) (b.shell.rep N) ≤ (b.shell.rep N).P := by
    simpa only [sightCost_rep, Shell.rep_P] using long
  exact {
    time i := by
      change (a i).time ∈ Ioo 0 (N*b.P)
      rw [← per ok]
      obtain ⟨l, u⟩ := (h.ready i).window
      exact ⟨one_pos.trans l, u.trans (sub_lt_self _ one_pos)⟩
    distinct := fun _ _ e => by_contra fun ne => (h.quiet ne).ne e
    patch := fun i => (ho i).1.1
    notMem_locus := fun i => (ho i).1.2
    tube := fun i => room.tube (ho i)
    good := fun i => (h.ready i).good
    beam := beam
    clearI := ci
    clearX := fun i => (head.beams.visionX (beam i).sight).clear_of (ci i) cost
  }

variable [Requested] [Requested.API] [PBHAPI] [ReplyAPI] [KWF.API]

private theorem chooseBase (e : Env) :
    ∃ (s : Show e.θ) (n : ℕ) (g : Fin n → ℝ), ∃ pool r, Requested.valid e →
      ∃ (d : ℕ) (b : Scope e d), ∃ ker N ε,
        Qualification b ker N ε s g pool r := by
  by_cases he : Requested.valid e
  case neg => exact ⟨default, default, default, default, default, fun e => (he e).elim⟩
  obtain ⟨d, b, ok, pbh⟩ := PBHAPI.exists_pbh ((Requested.API.iff e).mp he)
  have dance := (hall ok).dance
  obtain ⟨ker, sound, pulse⟩ := KWF.API.kernel ok dance.toZoneOK dance.toFloor
  have Z := ok.geom
  have r := ok.reply
  let := Bench.rig b ker
  have : Design.OK := {
    dance := dance, sound := sound, pbh := pbh
    gamma := show 0 < b.τ.γ by linarith only [ok.fast, ok.slack, ok.rate]
    rate := ok.rate
    regC := ⟨fun h => (r.C_sm (Z.O_recv h)).cd, fun h => r.C_dilate (Z.O_recv h)⟩
    regS := ⟨fun h => (r.S_sm h).cd, fun h => r.S_dilate h⟩
    shiftC := fun h k v => by simpa only [← per ok] using! r.C_shift (Z.O_recv h) k v
    shiftS := fun h k => by simpa only [← per ok] using! r.S_shift h k
  }
  have late : ∀ᶠ N : ℕ in atTop, sightCost e.farm (cap false) b.shell ≤ N * b.shell.P :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const dance.period).eventually (eventually_ge_atTop _)
  obtain ⟨N, ⟨n, a, g, r, ε, h⟩, long⟩ := (design.and_eventually late).exists
  obtain ⟨pool, built, op, ha⟩ := mem_nhds_iff.mp h

  refine ⟨_, _, g, pool, r, fun _ => ⟨_, b, ker, N, ε, ok, rfl, inferInstance, pulse, op, ⟨_, ha⟩,
    fun ha => built ha, fun ha => tuple ok (built ha).pos long (built ha).ready, ?_⟩⟩
  intro a ha i j k l
  rw [show (b.s.rep N).P = N * b.shell.P by rw [per ok]; rfl]
  exact fun lt => dance.pair (dance.echoPair (built ha).ready i j k l lt).toOrdered

theorem makeReceipt : @Receipt _ _ _ makeBase := by
  have := exists_base
  refine Classical.epsilon_spec ?_
  choose s n g p r h using chooseBase
  let : Base := ⟨s, n, g, p, r⟩
  exact ⟨this, ⟨fun {e} => h e⟩⟩

end Selection

variable [Base] [Requested]

section Consequences

variable [Receipt]

theorem makeRenderBaseAPI : RenderBaseAPI where
  rendered he := by
    obtain ⟨_, b, ker, _, _, q⟩ := Receipt.spec he
    let := Bench.rig b ker
    obtain ⟨_, ha⟩ := q.nonempty
    rw [q.repeatShow]
    exact q.ok.render.rep (q.built ha).pos

omit [SiteCore] [SiteData] [StoryAPI]

theorem makePoolAPI : PoolAPI where
  good he := by
    obtain ⟨_, b, ker, _, _, q⟩ := Receipt.spec he
    let := Bench.rig b ker
    obtain ⟨_, ha⟩ := q.nonempty
    exact ⟨q.nonempty, q.openPool, q.tuple, (q.built ha).radius, (q.built ha).sign⟩

theorem makePoolPairsAPI : PoolPairsAPI where
  pairs he := by
    obtain ⟨_, _, _, _, _, q⟩ := Receipt.spec he
    exact ⟨q.pair⟩

end Consequences

/-! ## Desk after layout -/

open Stab.Ray Laser.Ray Laser.GlobalK Ultra

variable [Node.Theory] {N : ℕ}

omit [Base] [Tracks] [Stage] [Requested] [SiteCore] [SiteData] [StoryAPI] in
private theorem patch (K : Key) (dance : Dance e.farm b.shell b.O)
    (core : K.Core)
    (h : GroupReady b.shell b.O N K.fleet.node) (g : K.fleet.g = b.shell.i)
    (p : K.fleet.P = N * b.shell.P) : ∃ J, Patch b K J := by
  have mem : {l | l ∈ K.fleet.labels ∧ ∀ i, K.fleet.sky i l ∈ b.O} ∈ 𝓝 0 := by
    refine (K.fleet.labels_open.eventually_mem core.geometry.zero_label).and
      (eventually_all.mpr fun i => ?_)
    unfold Fleet.sky
    rw [g]
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (dance.spot_mem (h.ready i).toAdmitted)
  obtain ⟨U, u, V, v, free⟩ := mem_nhds_prod_iff.mp (eventually_all.mpr
    (fun i => eventually_all.mpr fun j => dance.patch h i j))
  refine ⟨_, inter_mem mem (inter_mem u v), fun _ l => l.1.1, fun i _ l => l.1.2 i, ?_⟩
  intro i j k l l' hl hl'
  unfold Fleet.sky
  rw [g, p]
  exact free (a := (l, l')) ⟨hl.2.1, hl'.2.2⟩ i j k

variable [Layout] [HeaderFace] [GeometryAPI] [Frame.ReadingAPI] [Wedge.MoldAPI]
  [Layout.Suit] [Optics.Threats] [Layout.World] [Layout.Basic]

variable {M : Wedge.Mold} {scale : Scale} {δ r : Hy ℝ}
  {dev : Fin (Base.count e) → Hy Device}
  {ker : Kernel} {ε : ℝ}

private theorem install
    (q : Qualification b ker N ε (Base.show0 e) (Base.gain e) (Base.pool e) (Base.radius e))
    (he : Requested.valid e) (set : Settings e M scale δ r dev) :
    Installed b (socket e M scale 1) N := by
  let := Bench.rig b ker
  have := q.rig
  have play := q.built (Layout.Basic.nodes he)
  have valid := Layout.World.valid he
  have header := q.ok.render.bare.good.header
  have story := q.ok.render.bare.story
  let s := Base.show0 e
  have sh : s = b.s.rep N := q.repeatShow
  have g : (Layout.fleet e).g = b.g := by change s.site.i = _; rw [sh]; rfl
  have p : (Layout.fleet e).P = N * b.P := by change s.P = _; rw [sh]; rfl
  have away : (Layout.fleet e).lanes ⊆ b.punctured := by
    intro x hx
    have ne : sp x ≠ (s.site.shell.red (x 0)).1 := valid.safe.full.away hx
    rw [sh] at ne
    exact ne
  have off {x} (hx : x ∈ b.punctured) : s.ref.view.coord x ≠ 0 := by
    rw [sh]
    have slot := story.aligned
    intro zero
    have ray := slot.facts.pRay_eq (x 0)
    rw [story.seam, header.pRay_red] at ray
    have hit := (slot.good (x 0)).ok.X_inv (sp x)
    change Frame.Slot.inv (b.s.slots (x 0)).1 (sp x) = 0 at zero
    rw [zero] at hit
    exact hx (hit.symm.trans (congrArg Prod.fst ray))
  obtain ⟨_, _, fit⟩ := set.built.fit

  refine {
    core := set.core
    framed := Layout.Basic.framed he
    base := by change s.u.uncurry = _; rw [sh]; rfl
    param := by change (s.scene.env s.u).uncurry = _; rw [sh]; rfl
    g := g, pos := play.pos, period := p
    radius := rfl
    heart := ?_
    punctured := away
    diamond := ?_
    extra := ⟨(socket e M scale 1.5).zone, set.larger, ?_⟩
    patch := patch _ OK.dance set.core play.ready g (by rwa [per q.ok])
  }
  · intro x hx
    have gap : s.ref.h.gap x ≤ 0 := by rw [sh]; exact hx.1
    have hn := off hx.2
    exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (subset_closure (set.built.covers x gap hn)) hn
  · intro i x hx
    have hit : x ∈ closure (Layout.fleet e).collision :=
      subset_closure (Fleet.mem_collision hx)
    have inner := (valid.safe.tube hit).trans header.farm.rho_lt
    have inside : x ∈ b.inside :=
      sub_neg.mpr (inner.trans ((by norm_num : (0.001:ℝ) < 0.0995).trans
        (header.front.band _ _).1))
    have out : x ∉ s.scene.setup.locus := Set.disjoint_left.mp valid.locus hit
    rw [sh] at out
    exact ⟨q.ok.geom.inside_heart inside, out⟩
  · intro x hx
    exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx.1 (off (away hx.2))

variable [MacroAPI] [StateAPI] [Sky.ReadAPI] [Loop.API] [Receipt]

private theorem run (he : Requested.valid e) (set : Settings e M scale δ r dev) :
    (∀ i, (socket e M scale 1).Pocket i δ r (dev i)) ∧
    ∀ R, Base.radius e ≤ R → ∀ (z : Hy ℂ) (h : Hy ℝ),
      Ev (h ∈ Icc (0:ℝ) 1 ∧
        ‖z‖ ∈ Icc (Real.exp (-2 * (Base.show0 e).γ * (Base.show0 e).P)) R ∧
        (h = 1 ∨ ‖z‖ = R)) →
      (socket e M scale 1).Playback (Base.show0 e) δ r dev z h := by
  obtain ⟨d, b, ker, N, ε, q⟩ := Receipt.spec he
  let : Bench.Console := ⟨e, d, b, ker, N, socket e M scale 1, Base.gain e, Base.radius e,
    ε, δ, r, dev⟩
  have : Bench.Ready :=
    ⟨q.ok.geom, MacroAPI.macros q.ok, per q.ok, q.ok.slack, q.rig, q.pulse, install q he set,
      q.built (Layout.Basic.nodes he), set.time, set.angle, set.design⟩
  rw [q.repeatShow]
  exact ⟨Bench.pocket, fun _ hR z h pin => Bench.pinned (z := z) (h := h) hR pin⟩

theorem makeDeskAPI : DeskAPI where
  pocket he _ _ _ _ _ set := (run he set).1
  playback he _ _ _ _ _ set _ hR _ _ := (run he set).2 _ hR _ _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Port.Control.makeBase
  SmoothBranching.Stab.Port.Control.makeReceipt
  SmoothBranching.Stab.Port.Control.makeRenderBaseAPI
  SmoothBranching.Stab.Port.Control.makePoolAPI
  SmoothBranching.Stab.Port.Control.makePoolPairsAPI
  SmoothBranching.Stab.Port.Control.makeDeskAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
