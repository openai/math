module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Loom

/-!
# The sensing target and the displacement adjoint

Paper III §§N2–3. Loom (`Yields` etc.) should let us actuate
via kicks: `Plays` below. But how to sense? In the final fabric
we'll have access to pairings on stress and spool. Here the target
is expressed *before* reducing stress or adding the specific thread
`coil`. We need to pair force against displacement and extra thread
against the spool; see `Listens` below.

Think of `Y` as the displacement in the system with reduced stress,
`Y + Δ` as the desired restored version. Even though the pairing
against `Y` uses force, *not* reduced force, we will be able to
transfer the pairing identity. That final playback step is handled
in Playback.

Sensing hinges on the displacement adjoint. We can probe displacement
(or incident, via the adjoint), but are constrained to forces of zero
mean. Here's where the impulse ODE and translation gauge enter: one
can adjust any displacement test for the mean constraint without
changing its incident pairing (`balance`). Full construction in
Synthesis.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

/-! ## The synthesis goals -/

section

variable [Latched]

/-- Positive leg: kicks and hold. -/
def Plays : Prop :=
  Yields .plus l.toss (fun i f => bundle 0 0 (l.retain i f))

/-- A possible history for reception. Trial, displacement Y,
spool (auxiliary state e, displacement correction Δ, hold).
The auxiliary state plus the displacement eddy feeds velocity
in the displacement ODE. -/
structure Story where
  c : Contest (Pin n)
  team : Team
  d : ℝ
  Y : FieldOn AsymptoticVector3
  e : FieldOn AsymptoticVector3
  Δ : FieldOn AsymptoticVector3
  hold : FieldOn AsymptoticVector3
  trial : Trial v g a c team d
  response : RegularOn Y b.dom
  aux : RegularOn e b.dom
  initial : ∀ x ∈ Ω, Y (start, x) = 0
  ode : ∀ p ∈ b.slab span,
    dot Y p = g.Av p *ᵥ Y p + g.vo Ω team.Q (e + g.eddy Y) p
  inner : b.Holds v.R e
  shift : RegularOn Δ b.dom
  hold_reg : RegularOn hold b.dom
  base : b.Holds r.base hold

/-- Spool fields. -/
def Story.spool (s : Story) : FieldOn Spindle :=
  bundle s.e s.Δ s.hold

/-- Contribution needed from sensor. -/
def Story.goal (s : Story) (i : Node) : Input :=
  l.record s.c s.team (s.Y + s.Δ) s.hold i - beta s.c i

/-- Spacetime scalar tally. -/
def cash (f : FieldOn 𝓡) : 𝓡 :=
  intervalIntegral start finish fun t => (g.shot t).vol Ω (slice f t)

/-- An integral identity on spacetime; use a representative of
the integrand that's regular and compactly supported through the
whole venue. -/
def Ticket (f : FieldOn 𝓡) (c : 𝓡) : Prop :=
  ∃ y, b.Payload y ∧ EqOn f y (b.slab span) ∧ cash y = c

/-- A sensor target on unreduced fields. -/
structure Audible (φ : Story → Node → Input) : Prop where
  source : ∀ s i, Source Ω (φ s i)
  make : ∃ F Z, Yields .minus F Z ∧
    ∀ s i f, RegularOn f Ω →
      Ticket (fun p => F i f p ⬝ᵥ s.Y p + plait (Z i f p) (s.spool p)) (pay i f (φ s i))

/-- Negative leg: record memory. -/
def Listens : Prop :=
  Audible Story.goal

end

section

/-!
## Spacetime tickets
-/

namespace Ticket
variable {f h : FieldOn 𝓡} {c d : 𝓡}

theorem of_cash (hf : b.Payload f) (e : cash f = c) : Ticket f c :=
  ⟨_, hf, fun _ _ => rfl, e⟩

theorem congr (hf : Ticket f c) (e : EqOn h f (b.slab span)) : Ticket h c := by
  obtain ⟨y, w, q, b⟩ := hf
  exact ⟨y, w, e.trans q, b⟩

/-- Ticket can be redeemed in space-outer order, for the final accounting. -/
theorem redeem (hf : Ticket f c) (i : Node) :
    (pic i).vol Ω (interval start finish f) = c := by
  obtain ⟨y, w, q, rfl⟩ := hf
  refine ((pic i).vol_congr ?_).trans
    (vie.vol_interval board (time_mem i) start_mem finish_mem w)
  intro x hx
  exact intervalIntegral_congr fun _ ht => q ⟨(uIcc_of_le start_lt_finish.le).subset ht, hx⟩

theorem vanishes (hf : b.Payload f) (e : ∀ t ∈ span, g.volume Ω f t = 0) :
    Ticket f 0 :=
  of_cash hf
    ((intervalIntegral_congr (fun _ ht => e _ ((uIcc_of_le start_lt_finish.le).subset ht))).trans
    (by rw [intervalIntegral_const, smul_zero]))

theorem zero : Ticket (fun _ => 0) 0 :=
  vanishes .zero fun t _ => (g.shot t).vol_zero Ω

private theorem ni (hf : b.Payload f) :
    NearlyInternalOn (g.volume Ω f) (uIcc start finish) :=
  (vie.reg_volume board hf).ni.mono (board.interval.uIcc_subset start_mem finish_mem)

theorem add (hf : Ticket f c) (hh : Ticket h d) :
    Ticket (fun p => f p + h p) (c + d) := by
  obtain ⟨x, hx, r, rfl⟩ := hf
  obtain ⟨y, hy, s, rfl⟩ := hh
  refine ⟨_, hx.add hy, fun _ hp => congrArg₂ _ (r hp) (s hp),
    (intervalIntegral_congr ?_).trans (intervalIntegral_add (ni hx) (ni hy))⟩
  intro t ht
  have tm := board.interval.uIcc_subset start_mem finish_mem ht
  exact (vie.shot tm).vol_add openΩ (hx.source tm) (hy.source tm)

theorem mul (hf : Ticket f c) (α : 𝓡) : Ticket (fun p => α * f p) (α * c) := by
  obtain ⟨x, hx, r, rfl⟩ := hf
  refine ⟨_, hx.smul_left (.const α), fun _ hp => congrArg (α * ·) (r hp),
    (intervalIntegral_congr ?_).trans (intervalIntegral_smul (ni hx) α)⟩
  intro t ht
  have tm := board.interval.uIcc_subset start_mem finish_mem ht
  exact (vie.shot tm).vol_smul openΩ (hx.source tm) α

theorem neg (hf : Ticket f c) : Ticket (fun p => -f p) (-c) := by
  simpa only [neg_one_mul] using hf.mul (-1)

theorem cancel (hf : Ticket f c) (hh : Ticket h 0) {g : FieldOn 𝓡}
    (e : EqOn g (fun p => f p - h p) (b.slab span)) : Ticket g c := by
  have w := hf.add hh.neg
  rw [neg_zero, add_zero] at w
  exact w.congr (by simpa only [sub_eq_add_neg] using e)

theorem of_interval {t} (ht : t ∈ b.U) (hf : b.Payload f)
    (e : (g.shot t).vol Ω (interval start finish f) = c) : Ticket f c :=
  of_cash hf ((vie.vol_interval board ht start_mem finish_mem hf).symm.trans e)

theorem temporal (hf : b.Payload f)
    (e : ∀ x ∈ Ω, f (finish, x) = f (start, x)) : Ticket (dot f) 0 := by
  refine of_interval start_mem (hf.deriv board.openU.isOpen openΩ.isOpen _) ?_
  refine ((g.shot start).vol_congr ?_).trans ((g.shot start).vol_zero Ω)
  intro _ hx
  exact (interval_eq_sub board hf.reg start_mem finish_mem hx fun _ _ => rfl).trans
    (sub_eq_zero.mpr (e _ hx))

end Ticket

end

section

/-!
## Spacetime transposition for displacement

The formal adjoint equation for a test against displacement lets us
use the incident field, or change stress gauge, while listening.
There is a spool term paired against the auxiliary state: the exact
cost of transposing.
-/

/-- Transfer part of velocity. -/
abbrev tr := g.tr Ω

/-- Spatial evolution term in the adjoint equation for displacement tests.
This term (on a slice) also appears in the definition of Spool.effect
and in the latch stability proof. -/
def action (φ : FieldOn AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  g.Av p *ᵥ φ p - g.B p *ᵥ tr φ p

/-- Spacetime operator on displacement tests, negative adjoint
of the evolution operator on displacement itself. -/
def adj (φ : FieldOn AsymptoticVector3) : FieldOn AsymptoticVector3 :=
  dot φ + action φ

open Matrix
variable {φ ψ : FieldOn AsymptoticVector3}

variable [Projection]

theorem transfer : Kernel.Moving g b tr := vie.tr_vie board

theorem Ticket.transfer (hφ : b.Payload φ) (hψ : b.Payload ψ) :
    Ticket (fun p => tr φ p ⬝ᵥ ψ p - φ p ⬝ᵥ tr ψ p) 0 := by
  have q := hψ.dot_left (Loom.transfer.reg hφ)
  have r := hφ.dot_right (Loom.transfer.reg hψ)
  refine vanishes (q.sub r) ?_
  intro t ht
  have tm := venue.span ht
  have adj := ((vie.shot tm).tr_shot openΩ).adjoint
    (f := slice φ t) (g := slice ψ t) (hφ.source tm) (hψ.source tm)
  exact ((vie.shot tm).vol_sub openΩ (q.source tm) (r.source tm)).trans
    (sub_eq_zero.mpr adj)

omit [Params] [Loom] [Projection] in
private theorem transpose_identity {A B : AsymptoticMatrix3} (a : Aᵀ = A) (b : Bᵀ = -B)
    (d v t e y q z : AsymptoticVector3) :
    (d + (A *ᵥ v - B *ᵥ t)) ⬝ᵥ y + v ⬝ᵥ q + t ⬝ᵥ e =
      d ⬝ᵥ y + v ⬝ᵥ (A *ᵥ y + (q + z)) + (t ⬝ᵥ (e + B *ᵥ y) - v ⬝ᵥ z) := by
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add]
  rw [← dotProduct_transpose_mulVec A y v, ← dotProduct_transpose_mulVec B y t, a, b,
    neg_mulVec, dotProduct_neg, dotProduct_comm (A *ᵥ v), dotProduct_comm (B *ᵥ t)]
  abel

/-- Adjoint identity. -/
theorem Story.adjoint (h : Story)
    (hφ : b.Payload φ) (zero : ∀ x ∈ Ω, φ (finish, x) = 0) :
    Ticket (fun p => adj φ p ⬝ᵥ h.Y p + φ p ⬝ᵥ h.team.Q p + tr φ p ⬝ᵥ h.e p) 0 := by
  have time := Ticket.temporal (hφ.dot_right h.response) (fun x hx => by
    rw [zero x hx, h.initial x hx, zero_dotProduct, dotProduct_zero])
  have eddy := Loom.payload (vie.reg_eddy h.response) (day.support.eddy _)
  have both := time.add (Ticket.transfer hφ ((Loom.payload h.aux h.inner).add eddy))
  rw [add_zero] at both
  refine both.congr ?_
  intro p hp
  have product : dot (fun p => φ p ⬝ᵥ h.Y p) p = _ :=
    ((board.dot_at hφ.reg (sub hp)).dot (board.dot_at h.response (sub hp))).eqn
  beta_reduce
  rw [product, h.ode _ hp]
  exact transpose_identity (vie.spot p (sub hp)).lamp.sym (g p).transpose_B
    (dot φ p) (φ p) (tr φ p) (h.e p) (h.Y p) (h.team.Q p) (tr (h.e + g.eddy h.Y) p)

end

section

/-!
## Adjoints as profiles
-/

/-- A displacement test family, including a bill on its time derivative. -/
structure Tested (φ : Node → FieldOn AsymptoticVector3) (A : ℝ) : Prop extends
    Shape .minus id r.base φ A where
  slope : ∀ i, Tab web (dot (φ i)) A

/-- Minus shape on the base. In particular all displacement tests. -/
abbrev Listening (φ : Node → FieldOn AsymptoticVector3) (A : ℝ) :=
  Shape .minus id r.base φ A

variable {φ ψ : Node → FieldOn AsymptoticVector3} {A B : ℝ}

theorem Shape.payload (h : Listening φ A) (i) : b.Payload (φ i) :=
  Loom.payload (h.bill.tab i).reg ((h.holds i).mono baseR)

theorem Tested.mono (h : Tested φ A) (le : A ≤ B) : Tested φ B :=
  ⟨h.toShape.mono le, fun i => (h.slope i).mono le⟩

theorem Tested.add (h : Tested φ A) (g : Tested ψ B) : Tested (φ + ψ) (max A B) := by
  refine ⟨h.toShape.add g.toShape, fun i => ((h.slope i).add (g.slope i)).congr board.isOpen ?_⟩
  intro p hp
  exact ((board.dot_at (h.bill.tab i).reg hp).add
    (board.dot_at (g.bill.tab i).reg hp)).eqn

omit [Loom] in
theorem late_finish (i : Node) : time i - gap 686 < finish :=
  (sub_lt_self _ (cpowN_pos _)).trans_le (time_wide i).2

theorem Guard.final {i} {f : FieldOn AsymptoticVector3} (h : Guard .minus i f) :
    ∀ x ∈ Ω, f (finish, x) = 0 :=
  h finish finish_wide (late_finish i).not_gt

/-- The closed inactive interval has nonempty interior. -/
theorem Guard.deriv {i} {f : FieldOn AsymptoticVector3}
    (h : Guard .minus i f) (hf : RegularOn f b.dom) :
    Guard .minus i (dot f) := by
  intro t ht hn x hx
  have d := column_dot (hf.regAt (board.isOpen.mem_nhds ⟨venue.wide ht, hx⟩))
  have diff := col_uniqueDiffOn_Icc (max_lt
    (lt_of_le_of_lt start_wide.1 start_lt_finish) (late_finish i))
  have unq := diff t ⟨max_le ht.1 (le_of_not_gt hn), ht.2⟩
  refine unq.eq_deriv _ d.hasDerivWithinAt
    ((hasDerivWithinAt_const t _ _).congr ?_ (h t ht hn x hx))
  intro s hs
  obtain ⟨u, v⟩ := max_le_iff.mp hs.1
  exact h s ⟨u, hs.2⟩ v.not_gt x hx

theorem Tested.rate (h : Tested φ A) : Listening (fun i => dot (φ i)) A where
  bill := ⟨h.bill.store.cd board.isOpen _, h.slope⟩
  holds i := (h.holds i).cd board room.base.closed.isClosed _
  waits i := (h.waits i).deriv (h.bill.tab i).reg

theorem curl_sunny : Tab (sunny.box b) g.B (cost 545) :=
  (day.rate.A.transpose.sub day.rate.A).mono (max_le le_rfl le_rfl)

variable [HarmonicTransfer.FarApart]

theorem curl_price : Tab web g.B (cost 545) :=
  curl_sunny.restrict sunny_web.box

private theorem motion :
    Movement Ω wide (shifts (ball (cost 645) ∪ ∅) plan.pace) g.Y := by
  rw [union_empty]
  intro t ht x hx y hy
  exact JetBound.mono_set (day.move t ht x hx y hy) ((sunny_web.box (b := b)).thin (t, x))

variable [Projection]

theorem Shape.transfer_price (h : Listening φ A) : Bill web (fun i => tr (φ i)) A where
  store :=
    (vie.asScene board).store (fun s => s.tr Ω) (fun a => a.tr_scene.reg)
      board.openU (.const RegularOn.id) (fun _ _ hx => hx)
      room.base.closed (baseR.trans RΩ) h.bill.store h.holds
  tab i := transfer.tab motion (h.payload i).packed (h.bill.tab i)

omit [HarmonicTransfer.FarApart] in
theorem Guard.transfer {i} {f : FieldOn AsymptoticVector3} (h : Guard .minus i f) :
    Guard .minus i (tr f) := by
  intro t ht hn x hx
  have k := (vie.shot (venue.wide ht)).tr_shot openΩ
  exact (k.congr (f := slice f t) (g := 0) (fun _ => h t ht hn _) hx).trans (k.zero hx)

open Matrix

theorem Shape.flow (h : Listening φ A) :
    Listening (fun i => action (φ i)) (cost 545 * A) where
  bill :=
    have av : Tab web g.Av (cost 545) := day.rate.L.fst.snd.restrict sunny_web.box
    (((Bill.const av).mulVec h.bill).sub
      ((Bill.const curl_price).mulVec h.transfer_price)).mono (max_le le_rfl le_rfl)
  holds i := .of_zero fun p hp hn => by
    rw [action, (h.holds i).zero_at hp hn, game.curl.zero_at hp hn,
      mulVec_zero, zero_mulVec, sub_zero]
  waits i t ht hn x hx := by
    rw [action, h.waits i t ht hn x hx, (h.waits i).transfer t ht hn x hx,
      mulVec_zero, mulVec_zero, sub_zero]

theorem Tested.adjoint (h : Tested φ A) :
    Listening (fun i => adj (φ i)) (max A (cost 545 * A)) :=
  h.rate.add h.toShape.flow

omit [HarmonicTransfer.FarApart] in
theorem adj_add {f z} (hf : b.Payload f) (hz : b.Payload z) :
    EqOn (adj (f + z)) (adj f + adj z) b.dom := by
  intro p hp
  have vel := transfer.add hf hz hp
  have time : dot (f + z) p = _ :=
    ((board.dot_at hf.reg hp).add (board.dot_at hz.reg hp)).eqn
  simp only [adj, action, Pi.add_apply, time, vel, mulVec_add]
  rw [add_sub_add_comm, add_add_add_comm]

omit [HarmonicTransfer.FarApart] [Projection] in
theorem Shape.impulse (h : Listening φ A) :
    Chime .minus (fun i => g.volume Ω (φ i)) (cost 545 ^ 3 * A) where
  bill := volume_bill h.bill (fun i => (h.holds i).mono baseR)
  waits i t ht hn :=
    ((g.shot t).vol_congr (fun _ => h.waits i t ht hn _)).trans ((g.shot t).vol_zero Ω)

end

section

/-!
## Moment balance using the gauge

Solve the controlled finite-dimensional ODE for translation impulse,
anchored at the far end. This gives cheap, guard-preserving profiles
of the form `P c` with any required adjoint impulse. Crucially these
profiles annihilate admissible incident tests, purely by the trial's
gauge condition.
-/

open Matrix

/-- Temporal profile family. -/
abbrev Chord := Node → 𝓡 → AsymptoticVector3

/-- Solution to prescribed adjoint impulse m, via translation coefficients c. -/
structure Correction (m c d : Chord) : Prop where
  body : Bill web (fun i p => c i p.1) (cost 645)
  waits : ∀ i, ∀ t ∈ wide, ¬ Early i t → c i t = 0
  rate : Bill web (fun i p => d i p.1) (cost 645)
  derivative : ∀ i, ∀ t ∈ b.U, HasRegularDerivAlongAt t 1 (c i) (d i t)
  ode : ∀ i, ∀ t ∈ span,
    d i t + effect (g.shot t) Ω (fun x => a.P (t, x) *ᵥ c i t) = m i t

variable {m c d : Chord}

omit [Loom] in
private theorem inactive_primitive {i} {f : 𝓡 → AsymptoticVector3}
    (w : ∀ t ∈ wide, ¬ Early i t → f t = 0)
    {t} (ht : t ∈ wide) (hn : ¬ Early i t) :
    intervalIntegral finish t f = 0 := by
  refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans
    (by rw [intervalIntegral_const, smul_zero])
  intro s hs
  rw [uIcc_of_ge ht.2] at hs
  exact w s ⟨ht.1.trans hs.1, hs.2⟩ ((le_of_not_gt hn).trans hs.1).not_gt

private theorem derivative_primitive {f : 𝓡 → AsymptoticVector3}
    (hf : RegularOn f b.U) {t} (ht : t ∈ b.U) :
    HasRegularDerivAlongAt t 1 (fun t => intervalIntegral finish t f) (f t) := by
  have op := board.openU.isOpen
  refine ⟨(RegularOn.ci (f := fun _ => f) (hf.comp RegularOn.id.snd
    (fun _ hp => board.interval.uIcc_subset finish_mem hp.1 hp.2)) (.const _) .id
    (.of_isOpen op) op.uniqueDiffOn).regAt (op.mem_nhds ht), ?_⟩
  rw [dirDerivWithin_one, derivWithin_univ]
  exact ((hasDerivWithinAt_intervalIntegral board.interval hf.ni finish_mem ht).hasDerivAt
    (op.mem_nhds ht)).deriv

/-- Solve by fundamental matrix. -/
theorem correct [HarmonicTransfer.FarApart] (hm : Chime .minus m (cost 644)) :
    ∃ c d, Correction m c d := by
  obtain ⟨U, V, G⟩ := game.gauge
  let f i t := V t *ᵥ m i t
  let z i t := intervalIntegral finish t (f i)
  have bf : Bill (weavePlan.clock b.U) f (cost 548 * cost 644) :=
    (Bill.const G.vprice).mulVec hm.bill
  have bz : Bill web (fun i p => z i p.1) (cost 548 * cost 644) :=
    bf.clock.integrate board speed finish_wide
  have u : Bill web (fun _ : Node => fun p => U p.1) (cost 548) :=
    .const (.clock G.u)
  refine ⟨(fun i t => U t *ᵥ z i t),
    (fun i t => dirDerivWithin univ 1 U t *ᵥ z i t + U t *ᵥ f i t),
    (u.mulVec bz).mono (by tfast), ?_,
    (((Bill.const (Tab.clock G.d)).mulVec bz).add
      (u.mulVec bf.clock)).mono (by tfast), ?_, ?_⟩
  · intro i t ht hn
    have e : z i t = 0 := inactive_primitive (fun s hs hn => by
      unfold f; rw [hm.waits i s hs hn, mulVec_zero]) ht hn
    rw [e, mulVec_zero]
  · intro i t ht
    exact ((G.u.reg.regAt (board.openU.isOpen.mem_nhds ht)).cdat 1).mulVec
      (derivative_primitive (bf.tab i).reg ht)
  · intro i t ht
    rw [add_right_comm, G.ode t ht, zero_add]
    unfold f
    rw [mulVec_mulVec, G.id t ht, one_mulVec]

/-- Test lifting translation coefficients. -/
def raise (c : Chord) (i : Node) (p : Event) : AsymptoticVector3 :=
  a.P p *ᵥ c i p.1

namespace Correction
variable [HarmonicTransfer.FarApart]

theorem test (h : Correction m c d) : Tested (raise c) (cost 646) where
  bill := ((Bill.const lift).mulVec h.body).mono (by tfast)
  holds i := .of_zero fun p hp hn => by rw [raise, game.lift.zero_at hp hn, zero_mulVec]
  waits i t ht hn x _ := by rw [raise, h.waits i t ht hn, mulVec_zero]
  slope i := by
    refine ((((game.slope.restrict plan_web.box).mulVec (h.body.tab i)).add
      (lift.mulVec (h.rate.tab i))).mono (by tfast)).congr board.isOpen ?_
    intro p hp
    exact ((board.dot_at lift.reg hp).mulVec
      ((h.derivative i p.1 hp.1).comp HasRegularDerivAlongAt.id.fst)).eqn

/-- Mean time derivative on a lifted profile. -/
theorem slope_mean (h : Correction m c d) (i) {t} (ht : t ∈ span) :
    g.volume Ω (dot (raise c i)) t = d i t := by
  have e : EqOn (g.volume Ω (raise c i)) (c i) span :=
    fun t ht => game.mean t ht (c i t)
  have p := h.test.toShape.payload i
  have tm := venue.span ht
  have D := h.derivative i t tm
  rw [← D.eqn, ← vie.dirDerivWithin_volume board p tm, dirDerivWithin_one, dirDerivWithin_one,
    derivWithin_univ, derivWithin_univ]
  have r := (vie.reg_volume board p).regAt (board.openU.isOpen.mem_nhds tm)
  exact (col_uniqueDiffOn_Icc start_lt_finish t ht).eq_deriv _
    r.diff.hasDerivAt.hasDerivWithinAt
    (D.reg.diff.hasDerivAt.hasDerivWithinAt.congr (fun _ => @e _) (e ht))

theorem adj_mean [Projection] (h : Correction m c d) (i) {t} (ht : t ∈ span) :
    g.volume Ω (adj (raise c i)) t = m i t := by
  have s := h.test
  have tm := venue.span ht
  refine ((vie.shot tm).vol_add openΩ
    ((s.rate.payload i).source tm)
    ((s.toShape.flow.payload i).source tm)).trans ?_
  exact (congrArg₂ _ (h.slope_mean i ht) rfl).trans (h.ode i t ht)

end Correction

variable [HarmonicTransfer.FarApart] [Projection]

/-- Given a displacement test φ and target adjoint impulse m,
change the test to attain the target, preserving the incident pairing.
This is the nonlocal adjustment actually needed to send the test
via balanced forces. -/
theorem balance {φ} (hφ : Tested φ (cost 642)) (hm : Chime .minus m (cost 643)) :
    ∃ ψ, Tested ψ (cost 646) ∧
      (∀ i, ∀ t ∈ span, g.volume Ω (adj (ψ i)) t = m i t) ∧
      ∀ (s : Story) i, Ticket (fun p => ψ i p ⬝ᵥ s.team.Q p) (pairs v g (φ i) s.team.Q) := by
  let old i := g.volume Ω (adj (φ i))
  have r := hφ.adjoint.impulse
  have target : Chime .minus (m - old) (cost 644) :=
    ⟨(hm.bill.sub r.bill).mono (by tfast), fun i t ht hn => sub_eq_zero.mpr
      ((hm.waits i t ht hn).trans (r.waits i t ht hn).symm)⟩
  obtain ⟨c, d, h⟩ := correct target
  refine ⟨φ + raise c, (hφ.add h.test).mono (max_le (by tfast) le_rfl), ?_, ?_⟩
  · intro i t ht
    have tm := venue.span ht
    refine ((g.shot t).vol_congr ?_).trans (((vie.shot tm).vol_add openΩ
      ((hφ.adjoint.payload i).source tm)
      ((h.test.adjoint.payload i).source tm)).trans ?_)
    · exact fun _ hx => adj_add (hφ.toShape.payload i) (h.test.toShape.payload i) ⟨tm, hx⟩
    · change old i t + g.volume Ω (adj (raise c i)) t = _
      rw [h.adj_mean i ht, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  · intro s i
    have z := Ticket.vanishes ((h.test.toShape.payload i).dot_right s.trial.reg)
      (fun t ht => s.trial.gauge t ht (c i t))
    have w := (Ticket.of_cash ((hφ.toShape.payload i).dot_right s.trial.reg) rfl).add z
    rw [add_zero] at w
    exact w.congr (fun _ _ => add_dotProduct ..)

end

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
