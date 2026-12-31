module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.ControlBench
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Liaison
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Bench

open scoped Names

open_stabilization_methods

/-!
# Play reconstruction and accounting

At the working console. Diamond and duty lemmas; local through-node
response (`pocket`); patchwork to identify the active part of the
force.

Then: add up the actual active and passive
through-wave pulses. Show predicted readings are real, reconstruct
the play with all local devices responding and the macro force
correct, and get the passive tests in the pure case.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open SmoothBranching.Stab.Laser hiding pulse
open Branching.Stab.Laser hiding pulse
open Stab.Ray Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Laser.GlobalK Branching.EAlg SmoothBranching.EAlg Design Transport SmoothBranching.Ultra Set Filter Branching.Stab.Port.Control.Salon SmoothBranching.Stab.Port.Control.Salon
open scoped Topology ContDiff SmoothBranching.FastInstances

open Console Bench.Ready
variable [Tracks] [Console] [Ready]

attribute [local instance] rigI Ready.rig

section Sender

/-! ## Diamond and duty utilities -/

variable {i : Index} {A : Set Label}

lemma admitted (i : Index) : Admitted b.shell b.O (fleet.node i) :=
  (built.ready.ready (.inl i)).toAdmitted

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
    exact cd_spot (admitted i)
  obtain ⟨c, m⟩ := h.self_of_nhds
  intro l hl
  exact ⟨(AllJetAt.of_near c hl).comp_left
    (t.sky (zones.O_recv m) (hl.map c.continuousAt)),
    fun _ => (tone.and (hl.ev h)).mono fun e =>
      (e.1.sky (zones.O_recv e.2.2)).cd.comp _ e.2.1⟩

section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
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
    (emit : Emits β δ r Z) (pulse : problem i δ r τ Z p F A)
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
lemma pulse_past (h : problem i δ r τ Z p F A) : Ev (Past τ F) := by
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
  obtain ⟨Z, emits, demand, causal⟩ := localPlay built.margin built.le
    (admitted i) (built.mild i) time hangle (devices i) hh input
  have vanZ : Ev (∀ l ∈ duty δ r, fleet.clock i l.1 ≤ τ → Z l = 0) := by
    filter_upwards [causal, zeroY, label_mem, read_zero tg pg i] with _ c zero mem read0 l hl t
    refine c l hl fun x hx h => ?_
    have le := (geo.clock_mono i).monotoneOn (abs_lt.mp (geo.label_time (mem hx)))
      (abs_lt.mp (geo.label_time (mem hl))) h |>.trans t
    rw [Pi.add_apply, zero x hx le, read0 x hx le, add_zero]

  obtain ⟨p, F, q⟩ := pulses K N run i δ r τ time hangle near Z emits vanZ _ univ_mem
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
    (h : problem i δ r τ Z p F A) :
    Ev (Patchwork i Z F) := by
  filter_upwards [h.eqn, h.pole.support] with _ eq support y m out
  have e : p =ᶠ[𝓝 y] 0 := mem_of_superset ((compact_hole i).isClosed.isOpen_compl.mem_nhds out)
    (fun _ hy => by_contra fun ne => hy (support ne))
  rw [← eq y ⟨m, fun a => out a.1⟩]
  change _ = _ + Distr.lapp K.lc p y
  rw [Distr.lapp_congr e, Distr.lapp_zero, Pi.zero_apply, add_zero]

end

/-! ## Repeated pulse accounting -/

open SmoothBranching.Stab.Port.Control.Loop (Strip)

abbrev density (Z : Strip) (a : Bool) (l : Label) : ℝ := side a (Z l)

def capital (u : Loom) : Design.State := duo fun a => b.B (u.A (probe a))

def Band (z : ℂ) : Prop := ‖z⁻¹‖ < Real.exp (-b.r*fleet.P)

lemma rate : b.r ≤ 0 := by
  have g : 0 < b.τ.γ := OK.gamma
  have h : 4*b.τ.γ < b.η := OK.rate
  linarith only [g, h, slack]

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

/-- One sender account and its opening price at a receiver. -/
structure Account (z : ℂ) (w : Bill) (u : Loom) : Prop where
  laws : Loom.Laws fleet.P z u
  late : Late 0 u.H
  credit : w.cash = capital u

def Price (w : Bill) (u : Loom) (rx : Sky) (short : Bool → ℝ) :=
  ∀ k : ℕ, ∀ a,
    let c := rx.shift (k*fleet.P)
    side a (w.tap c) =
      b.read (b.ret (u.A (probe a))) c + if k = 0 then short a else 0

namespace Account

variable {z : ℂ} {w : Bill} {u : Loom} (h : Account z w u)
    {rx : Sky} {s : Bool → ℝ} (p : Price w u rx s)
include h p

lemma delayed (k : ℕ) :
    let c := rx.shift ((k+1)*fleet.P)
    w.fee c = mic b c (Cx.map b.green u.A) := by
  have price := p (k+1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ↓reduceIte, add_zero] at price
  refine side_ext (fun a => ?_)
  rw [Bill.fee, h.credit, map_sub, price, look_probe, capital, view_duo, mic_probe, Cx.map_apply,
    ← Pi.sub_apply, ← map_sub, ← macros.ret_green (h.laws.brief _), sub_sub_cancel]

lemma echoes_eq (m : rx ∈ b.recv) (hz : Band z) :
    w.echoes N z⁻¹ rx = mic b rx (Cx.map b.green u.J) := by
  simp_rw [Bill.echoes, period_eq, Nat.cast_add, Nat.cast_one, h.delayed p]
  exact (h.laws.repeats macros m run.period rate hz zones.recv).limUnder_eq

/-- Invoice records the full repeat reading plus short reading. -/
lemma bill (hz : Band z) (m : rx ∈ b.recv) (t : rx.t ≤ fleet.P) (a : Bool) :
    side a (w.invoice N z⁻¹ rx) =
      b.read (weave b u (probe a)) rx + s a := by
  have price := p 0 a
  simp only [Nat.cast_zero, zero_mul, shift_zero, ↓reduceIte] at price
  rw [Bill.invoice, h.echoes_eq p m hz, map_add, price, ← mic_probe rx (weave b u), weave,
    map_add, h.laws.ret_current macros m h.late (by rwa [zero_add]), map_add,
    mic_probe rx (Cx.map b.ret u.A), Cx.map_apply, add_right_comm]

end Account

/-! ## Receiver zones -/

abbrev Map := Slot → Set Sky
variable {W : Map}

structure City (W : Map) : Prop where
  edges : Kernels.Zones N W
  patch (i : Slot) : W i ∈ 𝓝 ((nodes i).spot b.g 0)

structure Seat (W : Map) (j : Slot) (x : Sky) : Prop where
  zone : x ∈ W j
  time : x.t ≤ fleet.P

namespace City

variable (c : City W) {j : Slot} {x : Sky} (s : Seat W j x)
include c s

lemma recv : x ∈ b.recv := zones.O_recv (c.edges.area _ s.zone)

lemma shift (k : ℕ) : x.shift (k*fleet.P) ∈ b.recv := by
  simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc, ← run.period]
    using! zones.recv.shift (c.recv s) ((k:ℤ)*N)

lemma cross {y i} (ne : i ≠ j) (hy : y ∈ W i) (k : ℕ) :
    Free b.shell b.O y (x.shift (k*fleet.P)) ∨ (x.shift (k*fleet.P)).t < y.t := by
  rcases k.eq_zero_or_pos with rfl | pos
  · rw [Nat.cast_zero, zero_mul, shift_zero]
    exact (c.edges.quiet (Ne.symm ne) s.zone hy).imp_right fun h => h.earlier.lt
  · left
    have : fleet.P = N * b.shell.P := by rw [Ready.period]; exact run.period
    rw [this]
    exact c.edges.later _ _ s.zone hy k pos

end City

def apron (W : Map) (i : Index) : Set Label :=
  (fleet.sky i) ⁻¹' W (.inl i)

lemma City.apron [Node.Theory] (c : City W) (i) :
    apron W i ∈ 𝓝 0 := by
  rw [Bench.apron, ← venue]
  exact (cd_spot (admitted i)).self_of_nhds.1.continuousAt (c.patch (.inl i))

def Audience (W : Map) (j : Pass) : Set Sky :=
  {x | Seat W (.inr j) x ∧ Secure fleet x}

lemma passive_time (j : Pass) : (here j).t ∈ Ioo 0 fleet.P := by
  rw [show (here j).t = (extra j).time from Node.stamp_zero _ _]
  have win := (built.ready.ready (.inr j)).window
  refine ⟨one_pos.trans win.1, win.2.trans ?_⟩
  change N * b.shell.P - 1 < K.fleet.P
  rw [Ready.period, run.period]
  exact sub_lt_self _ one_pos

lemma City.ticket (c : City W) (j : Pass) : Audience W j ∈ 𝓝 (here j) := by
  have t := (passive_time j).2
  have ct : Continuous Sky.t := (continuous_apply _).comp continuous_fst
  filter_upwards [c.patch (.inr j), ct.continuousAt (ge_mem_nhds t),
    secure j] with _ w u s using ⟨⟨w,u⟩,s⟩

lemma City.active [Node.Theory] (c : City W) (i) :
    Ev (∀ l ∈ duty δ r, Seat W (.inl i) (fleet.sky i l)) := by
  filter_upwards [duty_event time hangle (c.apron i), label_mem] with _ near ok l hl
  exact ⟨near _ hl, (run.framed.clocks_period _ _ (geo.label_time (ok hl))).2.le⟩

/-! ## Active pulse account -/

def slip (i : Index) (Z : Strip) := Bill.sample (sky (fleet.node i)) Z

def crumb (i : Index) (p : Bool → MeanFn) (j : Index) (l : Label) (a : Bool) : ℝ :=
  if i = j then K.readShort i (p a) l else 0

structure ActiveAccount (W : Map) (i : Index) (z : ℂ) (J : Set Label)
    (Z : Strip) (u : Loom) (p : Bool → MeanFn) : Prop extends Account z (slip i Z) u where
  tile : u = pulse fleet.P z u.A
  patch (a) : Patchwork i (density Z a) (u.A (probe a))
  active (j : Index) {l} : l ∈ J → Price (slip i Z) u (fleet.sky j l) (crumb i p j l)
  passive (j : Pass) {x} : x ∈ Audience W j → Price (slip i Z) u x 0

lemma ActiveAccount.direct {z : ℂ} {J Z u p}
    (h : ActiveAccount W i z J Z u p)
    {x : V 4} (hx : x ∈ K.zone) (d : Direct x) (w : ℂ) :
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

lemma single [Node.Theory] (c : City W) (i : Index) {Z} (emit : Emits β δ r Z) :
    ∃ p F, problem i δ r (start i) Z p F (apron W i) := by
  refine pulses K N run i δ r (start i) time hangle (near_start i) Z emit ?_ _ (c.apron i)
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
    (q : ∀ a, problem i δ r (start i) (density Z a) (p a) (F a) A) :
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

structure Reel (W : Map) (i : Index) (z : Hy ℂ) (Z : Hy Strip) (u : Hy Loom) (p : Hy (Bool → MeanFn)) :
    Prop where
  card : Loom.Card β fleet.P z u
  account : Ev (ActiveAccount W i z (duty δ r) Z u p)
  emits (a) : Emits β δ r (density Z a)
  jump (a) : problem i δ r (start i) (density Z a) (p a) (u.A (probe a)) (apron W i)

lemma record [Node.Theory] (c : City W) {z : Hy ℂ} (tz : Twister z) (i : Index)
    {Z : Hy Strip} (emit : ∀ a, Emits β δ r (density Z a)) :
    ∃ u p, Reel W i z Z u p := by
  choose p₀ F₀ q using fun a => single c i (emit a)
  let F : Hy (Bool → Force) := fun a => F₀ a
  let p : Hy (Bool → MeanFn) := fun a => p₀ a
  obtain ⟨locality, late, t, early⟩ := spool_pulse (F := F) (p := p) q
  let u : Hy Loom := pulse fleet.P z (spool F)
  have jump (a) : problem i δ r (start i) (density Z a) (p a) (u.A (probe a)) (apron W i) := by
    change problem _ _ _ _ _ _ (spool F (probe a)) _
    simp only [spool_probe]
    exact q a
  have card := pulseCard geo.P_pos locality late early tz.fin tz.inv tz.nz
  refine ⟨u, p, card, ?_, emit, jump⟩
  filter_upwards [card.laws, late,
    eventually_all.mpr fun a => patchwork (jump a),
    eventually_all.mpr fun a => (jump a).unstable,
    eventually_all.mpr fun a => (jump a).readings,
    eventually_all.mpr fun a => (jump a).readMore] with _ laws hl patch money active passive
  refine ⟨⟨laws, pulse_late geo.P_pos hl _, ?_⟩, rfl, patch, ?_, ?_⟩
  · rw [slip, venue]
    exact congrArg duo (funext fun a => (money a).symm)
  · intro j l hl k a
    simp only [slip, Bill.sample, venue, side_pack, crumb]
    simpa only [ite_and, and_comm, eq_comm] using! (active a j l hl k).symm
  · intro j x hx k a
    simp only [slip, Bill.sample, venue, side_pack, Pi.zero_apply, ite_self, add_zero]
    apply (passive a _ (c.shift hx.1 k) ?_ ?_).symm
    · rw [← run.g]
      exact fun t ht => hx.2 k t ht i
    · intro l hl
      exact c.cross hx.1 (show Sum.inl i ≠ Sum.inr j by simp) hl k

/-! ## Passive pulse account -/

def stub (ρ : Pen) (v : ℂ) := Bill.sample id (v • ρ.ink)

structure PassiveAccount (W : Map) (i : Pass) (z : ℂ) (ρ : Pen)
    (v : ℂ) (u : Loom) : Prop extends Account z (stub ρ v) u where
  price {j x} : Seat W j x → (.inr i ≠ j ∨ ρ = 0) → Price (stub ρ v) u x 0

omit [Tracks] [Console] [Ready] in
lemma colored (ρ : Pen) (v : ℂ) (y : Sky) (a : Bool) :
    side a ((v • ρ.ink) y) = Cx.probeReal v (probe a) * ρ y := by
  rw [← part_probe, Cx.probeReal_apply]
  change (probe a * (v * (ρ y : ℂ))).re = _
  rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

open MeasureTheory

lemma paint_slot [Pigment.API] (c : City W) {z : Hy ℂ} (tz : Twister z)
    {p : Hy (Program env.n)} {j : Pass} {t : ℂ}
    (s : Shot K.ω b.g b.s.u.uncurry (extra j) (span j) t (p.pen j) (p.emit j))
    {v : Hy (Fin env.n → ℂ)} (hv : ‖fader v j‖ ≲[β] 1) :
    Loom.Card β fleet.P z (p.loom fleet.P z v j) ∧
    Ev (PassiveAccount W j z (p.pen j) (fader v j) (p.loom fleet.P z v j)) := by
  have cr := cruise j
  have wk := wick (s.fresh cr.toStroke) (passive_time j) le_rfl
  have card := wk.card geo.P_pos tz.fin tz.inv tz.nz (probe_bound hv)
  refine ⟨card, ?_⟩
  obtain ⟨U, openU, region⟩ := paint _ (c.edges.area _ (mem_of_mem_nhds (c.patch (.inr j)))) _ cr
  obtain ⟨_, _, ink, send⟩ := s
  filter_upwards [card.laws, wk.late geo.P_pos z (Cx.probeReal (fader v j)),
    ink.tame.cd, ink.support U openU, ink.support _ (c.patch (.inr j)), send]
    with _ laws late cd support useW emit
  obtain ⟨money, fee⟩ := region _ cd support
  refine ⟨⟨laws, late, ?_⟩, ?_⟩
  · simp only [capital, stub, Bill.sample]
    refine congrArg duo (funext fun a => ?_)
    change _ = b.B (Salon.atom (p.emit j) _ (probe a))
    rw [atom_apply, map_smul, emit, money]
    simp only [id_eq, colored, mul_smul, integral_smul]
    rfl
  · intro l x seat sideCond k a
    simp only [stub, Bill.sample, side_pack, Pi.zero_apply, ite_self, add_zero]
    change _ = b.read (b.ret (Salon.atom (p.emit j) _ (probe a))) _
    rw [atom_apply, map_smul, map_smul, Pi.smul_apply, emit, fee _ (c.shift seat k)]
    · simp only [id_eq, colored, mul_assoc, integral_const_mul]; rfl
    · intro y hy
      rcases sideCond with ne|eq
      · exact c.cross seat ne (useW hy) k
      · rw [eq, tsupport_zero] at hy
        exact hy.elim

end Sender

open Stabilization
open SmoothBranching.Stab.Port.Control.Loop (Strip)

/-! ## Reconstruction -/

abbrev rep := b.s.rep N

abbrev Duo := Design.State

abbrev Stereo := Cx (Song env.θ)

structure Task where
  border : Bool
  test : Park.Trial env.n
  entry : Park.Ports env.n

abbrev Task.game (t : Task) : Game Index env.n :=
  ⟨N, nodes, kn, radius, tol, Salon.eta env.n, t.border, t.test, t.entry⟩

/-- Total song. -/
def total (x : Duo) (v : Loom) (u : Slot → Loom) : Stereo :=
  weave b v + Cx.map b.mode (column x) + ∑ i, weave b (u i)

/-- Total force. -/
def force (v : Loom) (u : Slot → Loom) : Wire :=
  v.total + ∑ i, (u i).total

/-- Total force except device emissions. -/
def payload (v : Loom) (u : Slot → Loom) : Wire :=
  v.total + ∑ j, (u (.inr j)).total

/-- External real offsets. -/
abbrev Lines := Bool → Index → Label → ℝ

/-- Feed the controller anticipating the external weave. -/
def feed (y : Lines) (v : Loom) (i : Index) : Strip :=
  fun l => Design.pack fun a => y a i l + read (weave b v (probe a)) i l

section Accounting
variable [UIdx]

def dial (z : ℂ) (pot : Pole.Pot env.n) (p : Program env.n) (y : Lines) (v : Loom) :
    Dial Index env.n :=
  ⟨δ, r, fun i => box i, fun i => kn.intensity i pot, z⁻¹, p.pen, feed y v, capital v⟩

structure Mix (t : Task) (W : Map) (z : ℂ) (pot : Pole.Pot env.n) (p : Program env.n)
    (y : Lines) (v : Loom) (R : Record Index env.n)
    (u : Slot → Loom) (pl : Index → Bool → MeanFn) : Prop where
  band : Band z
  ext : Loom.Laws fleet.P z v
  loop : Air t.game W (dial z pot p y v) R
  city : City W
  seat (i) : ∀ l ∈ duty δ r, Seat W (.inl i) (fleet.sky i l)
  act (i) : ActiveAccount W i z (duty δ r) (R.beam i) (u (.inl i)) (pl i)
  pass (i) : PassiveAccount W i z (p.pen i) (R.amp i) (u (.inr i))

namespace Mix

variable {t W z pot p y v R u pl} (m : Mix t W z pot p y v R u pl)
include m

local notation "d" => dial z pot p y v

omit [Ready] in
lemma cell (i) : Account z (R.bill t.game d i) (u i) := by
  rcases i with i|i
  · exact (m.act i).toAccount
  · exact (m.pass i).toAccount

omit [Ready] in
lemma balance (a : Bool) :
    column R.x (probe a*z) =
      (b.A^N) (column R.x (probe a)) + (b.A^N) (b.B (v.A (probe a))) +
      ∑ i, (b.A^N) (b.B ((u i).A (probe a))) := by
  have e := m.loop.ledger
  simp_rw [fun i => (m.cell i).credit, carry_apply] at e
  dsimp only [dial] at e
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
    Cx.map (Song.shift b.P N) (total R.x v u) = z • total R.x v u := by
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

lemma forecast {j rx} (seat : Seat W j rx)
    (s : Slot → Bool → ℝ) (price : ∀ i, Price (R.bill t.game d i) (u i) rx (s i))
    (a) :
    b.read (weave b v (probe a)) rx + side a (R.forecast t.game d rx) =
      b.read (total R.x v u (probe a)) rx + ∑ i, s i a := by
  have bill (i) :
      side a ((R.bill t.game d i).invoice t.game.P (d).q rx) = _ :=
    (m.cell i).bill (price i) m.band (m.city.recv seat) seat.time a
  simp only [Record.forecast, map_add, map_sum, look_probe, bill,
    total, Cx.add_apply, Cx.map_apply, Cx.sum_apply, Pi.add_apply,
    Finset.sum_apply, Finset.sum_add_distrib, add_assoc]
  rfl

lemma demands (i : Index) (a) :
    Device.Demands (box i) (kn.intensity i pot) δ r (density (R.beam i) a)
      (y a i + read (total R.x v u (probe a)) i + K.readShort i (pl i a)) := by
  refine ((m.loop.sends i).demand a).congr (fun l hl => ?_)
  have st := m.seat i l hl
  let s := Sum.elim (fun j => crumb j (pl j) i l) (fun _ : Pass => 0)
  have bill := m.forecast st s (by
    rintro (j | j)
    · exact (m.act j).active i hl
    · exact (m.pass j).price st (by simp)) a
  simp only [s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, crumb, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at bill
  simp only [Record.hear, Pi.add_apply, Function.comp_apply]
  rw [show sky (nodes (.inl i)) = _ from venue i, map_add, show (d).offset = feed y v from rfl,
    feed, side_pack, add_assoc, add_assoc]
  exact congrArg (y a i l + ·) bill

/-- If all weaves are accounted, passive audience hears the forecast. -/
lemma listen (h : weave b v = 0) (j : Pass) (dark : p.pen j = 0)
    (x : Sky) (ticket : x ∈ Audience W j) (w : ℂ) :
    b.read (total R.x v u w) x = (w * R.ear j x).re := by
  have mic_eq : mic b x (total R.x v u) = R.ear j x := by
    refine side_ext fun a => ?_
    rw [mic_probe, m.loop.passive j dark ticket.1.zone]
    have bill := m.forecast ticket.1 (fun _ => 0) (by
      rintro (i | i)
      · exact (m.act i).passive j ticket
      · exact (m.pass i).price ticket.1
          (or_iff_not_imp_left.mpr fun eq => (Sum.inr.inj (not_not.mp eq)) ▸ dark)) a
    simpa [h] using bill.symm
  rw [← mic_eq, ← smul_eq_mul, ← map_smul, re_mic, Cx.smul_apply, one_mul]

variable {i : Index}
variable {loc : V 4} (a : Bool)

lemma direct (hx : loc ∈ K.zone) (dir : Direct loc) :
    (force v u (probe a)).uncurry loc = (payload v u (probe a)).uncurry loc +
      ∑ j, ((u (.inl j)).A (probe a)).uncurry loc := by
  simp_rw [← fun j => (m.act j).direct hx dir]
  rw [show force v u = payload v u + ∑ j, (u (.inl j)).total by
      rw [force, Fintype.sum_sum_type, payload, add_assoc]
      ac_rfl]
  simp only [Ground.uncurry_apply, Cx.add_apply, Cx.sum_apply, Pi.add_apply, Finset.sum_apply]

lemma alone (hx : loc ∈ K.zone) (s : Alone i loc) :
    (force v u (probe a)).uncurry loc = (payload v u (probe a)).uncurry loc +
      ((u (.inl i)).A (probe a)).uncurry loc := by
  rw [m.direct _ hx s.direct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun j _ ne => ((m.act j).patch a).off hx (s.foreign ne)

lemma ray (hx : loc ∈ K.zone ∩ fleet.exterior) {l} (on : fleet.On i .out l loc) :
    (force v u (probe a)).uncurry loc - (payload v u (probe a)).uncurry loc =
      K.emission i (density (R.beam i) a) loc := by
  rw [m.alone _ hx.1 (alone_on hx.2 on), add_sub_cancel_left]
  exact (m.act i).patch _ loc hx.1 (by simpa using hx.2 i 0)

lemma off (hx : loc ∈ K.zone ∩ fleet.exterior) (h : ∀ j k l, ¬fleet.Echo j k .out l loc) :
    (force v u (probe a)).uncurry loc = (payload v u (probe a)).uncurry loc := by
  obtain ⟨dir, w⟩ := direct_off hx.2 h
  rw [m.direct _ hx.1 dir, Finset.sum_eq_zero, add_zero]
  exact fun j _ => ((m.act j).patch a).off hx.1 (w j)

end Mix

end Accounting

/-! ## Budgets -/

omit [Ready] in
lemma project_bound {x : Hy Duo} (hx : ‖x‖ ≲[β] 1) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    ‖column x w‖ ≲[β] 1 := by
  have le : Ev (‖column x w‖ ≤ ‖w‖ * ‖x‖) := by
    refine .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_))
    exact (Complex.abs_re_le_norm (w * x j)).trans
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm ..) (norm_nonneg _)))
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans ?_
  simpa only [one_mul] using (β.of_bound hw).mul hx

variable {z : Hy ℂ} {y : Hy Lines} {v : Hy Loom}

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
  refine Song.ext (Drive.ext (funext fun u => congrArg (fun dir => s.force (u+dir)) e) ?_ rfl)
    (Body.ext (funext fun u => congrArg (fun dir => s.u (u+dir)) e)
      (funext fun u => congrArg (fun dir => s.slots (u+dir)) e))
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

variable {t : Task} {W : Map} {pot : Hy (Pole.Pot env.n)} {p : Hy (Program env.n)}
    {R : Hy (Record Index env.n)} {u : Hy (Slot → Loom)}
    {pl : Hy (Index → Bool → MeanFn)}

section

variable (live : Ev (Mix t W z pot p y v R u pl))
    (play : Music b β (force v u) (total R.x v u))
    (recorded : ∀ i, Reel W i z (R.beam i) (u (.inl i)) (pl i))
    {F : Hy Wire} (eq : Ev (F = payload v u))
include live play recorded eq

lemma channel (a : Bool) :
    K.Channel rep δ r box (fun i => kn.intensity i pot) (F (probe a)) (fun i => y a i)
      (total R.x v u (probe a)) (fun i => pl i a) (fun i => density (R.beam i) a) where
  visit i := by
    refine visit (play.tone.mono fun g => g (probe a)) (play.tame (.const _))
      ((recorded i).emits a) ((recorded i).jump a) ?_ le_rfl
    filter_upwards [live, eq] with _ m e loc hx
    rw [e]
    exact m.alone a (geo.diamond i (fleet.diamond_mono i fits.le hx)) (alone_dia hx)
  reads i := by
    filter_upwards [play.tone, receives i] with _ t recv l hl
    rw [run.g]
    exact (t (probe a)).reads (recv l hl)
  demand i := live.mono fun m => m.demands i a
  force_on i := by
    filter_upwards [live, play.tone, eq] with _ m t e loc hx l on
    rw [current (t _), e]
    exact m.ray a hx on
  force_off := by
    filter_upwards [live, play.tone, eq] with _ m t e loc hx off
    rw [current (t _), e]
    exact m.off a hx off

lemma broadcast :
    K.Broadcast rep δ r box z (fun i => kn.intensity i pot) F (fun a i => y a i)
      (total R.x v u) (fun a i => pl i a) (fun a i => density (R.beam i) a) where
  shift := (live.and play.tone).mono fun e =>
    by rw [← e.1.monodromy]; exact Cx.ext fun w => final_shift (e.2 w)
  plays := play.tone.mono fun t w => (final_tone (t w)).1
  drive := play.tone.mono fun t w => by rw [current (t w), (t w).drive]
  slices := fun w hw => (play.tame hw).slice.congr
    (play.tone.mono fun t => (final_tone (t w)).2.symm)
  force := final_twined play (live.mono fun e => e.force_shift)
  channel := fun a => channel live play recorded eq a

end

/-! ## Passive measurements -/

lemma measures [Node.Theory] (c : City W)
    {F : Hy Wire} {song : Hy Stereo} (play : Music b β F song)
    {j : Pass} {ear : Hy (Sky → ℂ)}
    (hears : Ev (∀ x ∈ Audience W j, ∀ w, b.read (song w) x = (w * ear x).re))
    (tame : Tame .base ear) (cg : ℝ) :
    Measures rep (extra j) cg song (cg * fixedTest b.shell (extra j) ear) where
  reading := by
    have a := (built.ready.ready (.inr j)).toAdmitted
    filter_upwards [hears, tame.cd] with _ e cd w
    change cg • fixedTest Rig.shell _ (b.read (song w)) = part w (cg • fixedTest _ _ _)
    rw [map_smul]
    refine congrArg (cg • ·) (Eq.trans (fixed_congr a ?_) (fixed_map a cd.contDiffAt (part w)))
    exact mem_of_superset (c.ticket j) fun _ h => e _ h w
  reads hx := (play.tone.and (hx.mem (c.ticket j))).mono fun ⟨l,h⟩ w =>
    (l w).reads (c.recv h.1)
  cd hx := (play.tone.and (hx.mem (c.ticket j))).mono fun ⟨l,h⟩ w =>
    ((l w).sky (c.recv h.1)).cd
  jet {x} hx w hw := by
    have h := ((AllJetAt.const (Budget.bound_base.mpr hw)).mul
      (tame.jets x)).map Complex.reCLM
    simp only [mul_one] at h
    exact h.congr ((hears.and (hx.mem (eventually_eventually_nhds.mpr (c.ticket j)))).mono
      fun ⟨e,m⟩ => mem_of_superset m fun _ h => e _ h w)

lemma period_rep : Design.period N = rep.P :=
  congrArg ((N:ℝ) * ·) Ready.period

omit [Ready] in
lemma quiet [UIdx] (z pot p y F)
    (h : F = 0 ∧ ∀ a i, y a i = 0) :
    let v := external fleet.P z F
    (dial z pot p y v).Empty ∧ weave b v = 0 := by
  obtain ⟨rfl, e⟩ := h
  have w : weave b (external fleet.P z 0) = 0 := by simp [weave, external]
  refine ⟨⟨funext fun i => funext fun l => side_ext (fun a => ?_), ?_⟩, w⟩
  · simp [dial, feed, side_pack, e, w, read]
  · simp only [dial, external, capital]
    simp
    rfl

abbrev Match (t : Task) (pot : Hy (Pole.Pot env.n)) (z : Hy ℂ) :=
  Climate N radius t.border pot z t.test

variable [Node.Theory]

lemma report (h : Match t pot z)
    (g : Concert β t.game W (dial z pot p y v) R)
    (live : Ev (Mix t W z pot p y v R u pl))
    (play : Music b β (force v u) (total R.x v u))
    (bo : t.border = true)
    (q : Ev ((dial z pot p y v).Empty ∧ weave b v = 0)) :
    Report rep extra kn.readScale t.entry pot z p R.act (total R.x v u) (R.cup t.game) := by
  obtain ⟨s, tame⟩ := g.pure q.left
  have pos := (eta_pos env.n).le
  refine ⟨s.bounded_column, fun j dark => ?_, g.air.mono fun a => a.sensors bo, ?_, ?_⟩
  · exact measures ⟨g.zones,g.patch⟩ play
      (((live.and q).and dark).mono fun e => e.1.1.listen e.1.2.2 j e.2) (tame j) _
  · intro i e
    simp only [← period_rep]
    exact s.sound pos (eta_gap _) e h.near h.pot.snd
  · exact fun e lt _ => s.send pos (eta_gap _) e lt

/-! ## Building the reels -/

omit [Node.Theory] in
lemma Match.twist (h : Match t pot z) : Twister z := by
  refine ⟨h.nz, h.disk.mono fun lt => lt.trans_lt ?_, near_bound h.near⟩
  have per : Design.period N = fleet.P := period_rep.trans run.period.symm
  rw [growth, per, Real.exp_lt_exp]
  apply mul_lt_mul_of_pos_right _ geo.P_pos
  have pos := OK.gamma
  have r' : 4*Rig.γ < b.η := OK.rate
  linarith only [pos, r', slack]

omit [Ready] [Node.Theory] in
lemma amp_bound (cost : ‖R.act‖ ≲[β] 1) (i) : ‖R.amp i‖ ≲[β] 1 := by
  rcases i with _ | i | _
  · exact bconst ‖(0:ℂ)‖
  · exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_pi_norm _ i))).trans cost
  · exact bconst ‖(1:ℂ)‖

variable [StateAPI] [Sky.ReadAPI] [Pigment.API]

lemma reels
    (tz : Twister z) (valid : Program.valid K.ω rep extra span kn.sendScale t.entry p)
    (c : Loom.Card β fleet.P z v)
    (g : Concert β t.game W (dial z pot p y v) R) :
    ∃ (u : Hy (Slot → Loom)) (pl : Hy (Index → Bool → MeanFn)),
      Ev (Mix t W z pot p y v R u pl) ∧
      (∀ i, Reel W i z (R.beam i) (u (.inl i)) (pl i)) ∧
      Music b β (force v u) (total R.x v u) ∧
      Ev (payload v u = v.total + p.drive rep.P z R.act) := by
  have city : City W := ⟨g.zones, g.patch⟩
  have emits (i a) : Emits β δ r (density (R.beam i) a) :=
    packet_emits (g.pulses i) (g.air.mono fun e => (e.sends i).toPacket) a
  choose u pl deal using fun i => record city tz i (emits i)
  let s : Hy (Slot → Loom) := Sum.elim (fun i => u i) (p.loom fleet.P z R.act)
  have drawn (i) := paint_slot city tz (p := p) (valid i) (amp_bound g.cost i)
  refine ⟨s, fun i => pl i, ?_, deal, ?_, ?_⟩
  · filter_upwards [tz.band, c.laws, g.air, eventually_all.mpr city.active,
      eventually_all.mpr (fun i => (deal i).account),
      eventually_all.mpr (fun i => (drawn i).2)] with _ a b c d e f
    exact ⟨a, b, c, city, d, e, f⟩
  · have l := (music tz c).add (Music.mode macros (project_bound g.state))
    simp only [add_zero] at l
    refine l.add_sum Finset.univ ?_
    rintro (i|i)
    · exact music tz (deal i).card
    · exact music tz (drawn i).1
  · simp only [show rep.P = fleet.P from run.period.symm]
    exact .of_forall rfl

/-! ## Ready for service -/

theorem service : Service K rep δ r box kn radius extra span := by
  intro border R₀ large pot z pin entry clear p valid F good lines cost
  obtain ⟨test, match₀⟩ := climate period_rep rfl (one_pos.trans_le built.radius) large pin
  let t : Task := ⟨border, test, entry⟩
  have h : Match t pot z := match₀
  have tz := h.twist
  let v : Hy Loom := external fleet.P z F
  have c : Loom.Card β fleet.P z v :=
    externalCard ⟨good.profile, good.jets⟩ geo.P_pos tz.fin tz.nz
      (good.shift.mono fun e => Cx.ext fun w => funext (e w))
  let y : Hy Lines := fun a i => lines a i
  have cal : Calibrated β t.game (dial z pot p y v) :=
    ⟨⟨built, h.test, clear⟩, h.q, h.disk,
     fun i => Climate.level h (built.intensity_le i),
     fun i => h.pot.map_nhds (kn.intensity i).continuous.continuousAt, time, hangle, devices,
     fun i => (valid i).stamp, feed_setup cost tz c, capital_bound c⟩
  obtain ⟨_, R, g⟩ := cal.solve
  obtain ⟨_, _, live, recorded, play, line⟩ := reels tz valid c g
  refine ⟨R.act, _, fun G eq => ⟨_, _, broadcast live play recorded ?_⟩, column_bound g.cost,
    fun e => g.air.mono fun a => a.unbordered e,
    fun bo dark => ⟨_, report h g live play bo (dark.mono fun e => quiet _ _ _ _ _ e)⟩⟩
  simp only [v, total_external] at line
  exact (eq.and line).mono fun e => e.1.trans e.2.symm

omit [Console] [Ready] in
theorem makeReconstruction [Loop.API] : Reconstruction :=
  ⟨pocket, service⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Control.Bench.makeReconstruction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Bench
