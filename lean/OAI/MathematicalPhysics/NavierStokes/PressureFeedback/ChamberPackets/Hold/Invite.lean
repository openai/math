module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.CargoSpectrum
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Tickets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Stamp
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep

/-!
# Applying the coercivity and paste arguments

Completes the booking → Col → pricing argument. Starting with the
player (see Relief.lean) we

1. lift the booking's primitive law (on active labels, actual phase);
2. send it through the all-angle and RR arguments to get coercivity;
3. use it also for loaded calls, producing the matching forecast.

The common hypotheses on data sequences are in `Lobby`; the common
theorem is `Lobby.pilots`. See [Seat.lean](../Cargo/Seat.lean) for the conclusion and
[Sail.lean](../Cargo/Sail.lean) for wiring.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Cargo
open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastNormed FastVector FastPacket FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain

variable [param : Params] [Scale] {s : Scene} {c : Cameras} {f : RepresentativeSequence Staff}
variable {p : Placement} {d : RepresentativeSequence Draft} {ε : ℝ} {k : PacketField}
variable {T : RepresentativeSequence ℝ} {t : 𝓡}
  {X : RepresentativeSequence R3} {x : AsymptoticVector3}

/-! ## Payment up to approximate agreement -/

section

omit [Params]
open _root_.MeasureTheory

omit [Scale] in
lemma charge_sub {a b δ} {x : R3} {u v}
    (h : Charge a b x u δ) (g : IntervalIntegrable v volume a b) :
    Charge a b (x - ∫ t in a..b, v t) (u - v) δ := by
  obtain ⟨f, j, l, k⟩ := h
  refine ⟨_, j.sub g, fun t ht => ?_, ?_⟩
  · simpa using l t ht
  · rwa [intervalIntegral.integral_sub j g, sub_sub_sub_cancel_right]

/-- Lift a real primitive bill to a Col one. Only the model integrand `u`
has to be NI; we need a value match to `C` at all representatives
through the real spans.

Subtract an exact, smooth representative of that integrand. Suppose
the resulting bill exceeds `C` in Col; then on the real side the
residual integrand is much smaller than that bill (`narrow`), as is
the input charge error. Impossible by the compact span estimate. -/
lemma post {A B a b} (ha : Represents A (a : 𝓡)) (hb : Represents B (b : 𝓡))
    {U : RepresentativeSequence (ℝ → R3)} {δ E} (rx : VRep X x) (d : Tab δ E)
    (h : Ev i, A i ≤ B i ∧ B i - A i ≤ 2 ∧ Charge (A i) (B i) (X i) (U i) (δ i))
    {u} (ni : NearlyInternalOn u (Icc a b)) {C} (cost : E ≤ C)
    (near : ∀ T t, Represents T t → t ∈ Icc a b → (Ev i, T i ∈ Icc (A i) (B i)) →
      VNear (fun i => U i (T i)) (u t) C) :
    ‖x - intervalIntegral a b u‖ ≤ C := by
  by_contra! g
  have ab := ha.le hb (h.mono fun _ k => k.1)
  rw [← uIcc_of_le ab] at ni
  let L : AsymptoticVector3 →L[𝓡] Col R3 := toVc.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨v, j, s⟩ := NearlyInternalOn.exists_smooth (ni.clm L)
  have r := j.intervalIntegral ha hb (holds_of_all fun i => (s i).continuous.continuousOn)
  rw [intervalIntegral_clm ni L] at r
  let Y := fun i => X i - ∫ t in A i..B i, v i t
  let y := x - intervalIntegral a b u
  have ry : VRep Y y := rx.sub (VRep.iff_represents.mpr r)

  let R := fun i => 0.1 * ‖Y i‖
  have cut {V D} (a : Tab V D) (b : D ≤ C) : Ev i, V i < R i := by
    filter_upwards [a.lt_abs ((Tab.norm_vec ry).scale (show (0.1 : ℝ) ≠ 0 by norm_num))
      (b.trans_lt g)] with i w
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 0.1 * ‖Y i‖)] at w
    exact (le_abs_self _).trans_lt w
  have narrow : Ev i, ∀ t ∈ Icc (A i) (B i), ‖U i t - v i t‖ ≤ R i := by
    refine test_Icc ha hb fun T t z ht e => ?_
    obtain ⟨_, rz, c⟩ := near T t z ht e
    have b := rz.sub (VRep.iff_represents.mpr (j (Icc_subset_uIcc ht) z))
    exact (cut (Tab.norm_vec b) c).mono fun _ l => l.le
  apply of_holds_const
  filter_upwards [h, cut d cost, narrow] with i h d n
  have small : ‖Y i‖ < R i + (R i + R i) * 2 := by
    refine (charge_bound h.1
      (charge_sub h.2.2 ((s i).continuous.intervalIntegrable _ _)) n).trans_lt ?_
    refine add_lt_add_of_lt_of_le d (mul_le_mul (by gcongr) ?_ (abs_nonneg _) ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1)]; exact h.2.1
    · unfold R; positivity
  unfold R at small
  linarith [norm_nonneg (Y i)]

end

/-! ## The law through the actual phase -/

section

abbrev ratio (c : Cameras) (d : RepresentativeSequence Draft)
    (X : RepresentativeSequence R3) (T A : RepresentativeSequence ℝ) :=
  fun i => (d i).disc (c i) (T i) (A i) (X i)

/-- Discount match on the booking spans. -/
def Rate (c : Cameras) (f : RepresentativeSequence Staff)
    (d : RepresentativeSequence Draft) (D : Damping) : Prop :=
  ∀ ⦃X x T t A a⦄, VRep X x → Within f T t → Within f A a →
    (Ev i, A i ≤ T i) → Represents (ratio c d X T A) (D x t a)

/-- Physical-section address (use also with the muted geometry). -/
abbrev seat (s : Scene) (t : 𝓡) (x : AsymptoticVector3) : Pt := (t, x, s.g.phase x)

/-- Wind signal on labels and the required match at actual phase. -/
def Heard (s : Scene) (f : RepresentativeSequence Staff)
    (d : RepresentativeSequence Draft) (w : PacketField)
    (I : Set 𝓡) : Prop :=
  Line s w I ∧
  ∀ ⦃X x T t⦄, VRep X x → x ∈ s.active → Within f T t → t ∈ I →
    VRep (fun i => (d i).w (T i) ((d i).y (f i) (T i) (X i))) (w (seat s t x))

variable {D : Damping} {w : PacketField} {A : RepresentativeSequence ℝ} {a : 𝓡}

namespace Carrier

variable (g : Carrier s c f d p ε)
include g

abbrev earlier (f : RepresentativeSequence Staff) (T A : RepresentativeSequence ℝ) :=
  fun i => max (f i).a (min (A i) (T i))

lemma before (h : Within f T t) (r : Represents A a) (j : a ∈ Icc s.enter t) :
    Within f (earlier f T A) a ∧ (Ev i, earlier f T A i ≤ T i) := by
  have l : Ev i, earlier f T A i ≤ T i :=
    h.2.mono fun _ v => max_le v.1 (min_le_right ..)
  refine ⟨⟨?_, (l.and h.2).mono fun _ v => ⟨le_max_left .., v.1.trans v.2.2⟩⟩, l⟩
  simpa [min_eq_left j.2, max_eq_right j.1] using g.seats.a.max (r.min h.1)

lemma mellow (q : Rate c f d D) : Mellow s D s.rough := by
  constructor
  · intro t ht x _
    obtain ⟨T, h⟩ := g.within ht
    obtain ⟨X, r⟩ := VRep.exists_rep x
    refine ⟨fun i a => (d i).disc (c i) (T i) (max (f i).a (min a (T i))) (X i),
      fun A a j b => ?_⟩
    obtain ⟨ha, l⟩ := g.before h b j
    exact q r h ha l
  intro t ht x _ a j
  obtain ⟨T, h⟩ := g.within ht
  obtain ⟨ha, l⟩ := g.before h (represents_reprSeq a) j
  obtain ⟨X, r⟩ := VRep.exists_rep x
  exact Tab.le ⟨_, q r h ha l, rfl⟩ Tab.one ((g.raw.and l).mono fun _ v =>
    v.1.disc_le v.2 _)

end Carrier

abbrev arrears (ε : ℝ) := fee 880 * ε

namespace Player

open scoped DiffRules MatRules

variable (g : Player s c f d p ε k)
variable [Separated param] [ImpulseTheory]

include g

/-- Integrand match to price, using `Relief.vel` at actual phase. -/
lemma row (q : Rate c f d D) {I} (j : Heard s f d w I)
    (h : Within f T t) (r : VRep X x) (hx : x ∈ s.active)
    (ha : Within f A a) (m : a ∈ I) (l : Ev i, A i ≤ T i) :
    VNear (fun i => (d i).row (c i) (f i) (T i) (X i) (A i))
      (pour p D (selfVel s p k + w) t x (s.g.phase x) a)
      (arrears ε) := by
  have z := g.inner hx
  obtain ⟨v, rv, k0⟩ := (g.relief ha).vel g r z
  have v' := rv.add (j.2 r hx ha m)
  have y := g.view ha r z Represents.zero
  simp only [add_zero] at y
  have ta := g.span ha
  refine ⟨_, ((((y.2.1.inverse ((g.rigging.float ta).unit z _).ne_zero).apply
    v').cross y.2.2).smul (q r h ha l)), ?_⟩
  rw [cutAt, address, add_zero] at k0
  rw [pour, turn, Pi.add_apply]
  unfold seat
  trop [k0, g.money, g.rigging.icost ta z (s.g.phase x), g.rigging.ecost ta z (s.g.phase x),
    (g.mellow q).bound t (g.span h) x hx a ⟨ta.1, ha.1.le h.1 l⟩]

variable [NearlyInternal.ColKernelTheory]

/-- Price the charged error from the integral law between any two times on
active labels at actual phase. We can use a different wind match on
each interval. -/
lemma pay (q : Rate c f d D)
    (j : Heard s f d w (Icc a t))
    (ht : t ∈ s.rough.span) (lo : a ∈ Icc s.enter t)
    (hx : x ∈ s.active) :
    ‖k (seat s t x) - intervalIntegral a t (pour p D (selfVel s p k + w) t x (s.g.phase x)) -
      D x t a • k (seat s a x)‖ ≤ arrears ε := by
  let u := pour p D (selfVel s p k + w) t x (s.g.phase x)
  let R : Watch := ⟨a, t⟩
  have sub : R.span ⊆ s.rough.span := Icc_subset_Icc lo.1 ht.2
  have m := g.mellow q
  have ni : NearlyInternalOn u (Icc a t) :=
    ((m.ni t ht x hx).mono (Icc_subset_Icc lo.1 le_rfl)).smul
      (((g.boat.line.mono sub).add j.1).turn_ni (g.rigging.mono sub) hx _)
  obtain ⟨T, h⟩ := g.within ht
  obtain ⟨A, h', l⟩ : ∃ A, Within f A a ∧ (Ev i, A i ≤ T i) :=
    ⟨_, g.before h (represents_reprSeq _) lo⟩
  obtain ⟨X, r⟩ := VRep.exists_rep x
  obtain ⟨v, rv, cost⟩ := g.line h r
  obtain ⟨v', rv', cost'⟩ := g.line h' r

  have bill : ‖v - D x t a • v' - intervalIntegral a t u‖ ≤ arrears ε := by
    refine post h'.1 h.1 (rv.sub (rv'.smul (q r h h' l)))
      (g.fare.scale (show (64 : ℝ) ≠ 0 by norm_num))
      (U := fun i => (d i).row (c i) (f i) (T i) (X i)) ?_ ni (by trop [g.money]) ?_
    · filter_upwards [g.raw, h'.2, h.2, l, g.seats.workspace r (g.inner hx)]
        with i b z v w x0
      exact ⟨w, sub_le_self _ (b.woven.start.trans z.1) |>.trans (v.2.trans b.woven.stop),
        b.ticket z w v x0⟩
    · intro U v r' hv hw
      refine g.row q j h r hx ⟨r', ?_⟩ hv (hw.mono fun _ n => n.2)
      filter_upwards [hw, h'.2, h.2] with i y z v
      exact ⟨z.1.trans y.1, y.2.trans v.2⟩
  rw [sub_right_comm]
  refine um_trans ?_ bill
  rw [norm_sub_rev]
  unfold seat
  trop [cost, cost', m.bound t ht x hx a lo, g.money]

omit [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
/-- Initial law against any launch representative, allowing booking error. -/
lemma open_at (r : VRep X x) (hx : x ∈ s.g.W) {v}
    (rv : VRep (fun i => (d i).launch (X i)) v) :
    ‖k (seat s s.enter x) - v‖ ≤ arrears ε := by
  obtain ⟨_, y, j⟩ := g.line g.first r
  exact um_trans (um_symm (j.trans (by trop [g.money])))
    ((g.fare.bounds (y.sub rv) ((g.raw.and (g.seats.workspace r hx)).mono
      fun _ b => b.1.at_launch b.2)).trans (by trop [g.money]))

omit [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
lemma cold (n : Ev i, (d i).launch = 0) (x) (hx : x ∈ s.active) :
    ‖k (seat s s.enter x)‖ ≤ arrears ε := by
  obtain ⟨X, r⟩ := VRep.exists_rep x
  rw [← sub_zero (k _)]
  exact g.open_at r (g.inner hx) (VRep.zero.congr
    (n.mono fun _ z => by rw [z]; rfl))

end Player

omit [Params] in
lemma heard_zero (j : Ev i, (d i).w = 0) {I} : Heard s f d 0 I :=
  ⟨.zero, fun _ _ _ _ _ _ _ _ => VRep.zero.congr (j.mono fun _ z => by rw [z]; rfl)⟩

end

/-! ## Reading the booking -/

section

variable [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory]

namespace Player

section
variable (g : Player s c f d p ε k)
include g

omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
lemma collar : ∃ b, Mild k (s.showtime.labels b) :=
  ⟨0, g.mild.mono (prod_mono (subset_univ _) subset_rfl)⟩

lemma printing : Print s p k :=
  ⟨g.boat, g.script.shawl g.toCarrier g.collar,
    g.recording.shawl g.toCarrier g.boat.vel_mild,
    fun _ ht _ hx => g.recording.quiet g.toCarrier ht hx.1 (fun a => hx.2 a.1)⟩

/-- Sample amplitude via the booking and actual phase. -/
lemma price {q : ℚ} (e : fee 700 * ε ≤ fee q)
    (h : Ev i, ∀ t z, ‖(d i).k t z‖ ≤ (bills i).a q)
    (ht : t ∈ s.rough.span) :
    Cargo.Holds s t (fee q) k := by
  have a := (g.printing.letter.salvo g.toStagecraft subset_rfl).audible ht
  refine fun _ hx => a.listen g.toStagecraft ?_ hx
  intro x _
  obtain ⟨X, r⟩ := VRep.exists_rep x
  obtain ⟨_, w⟩ := g.within ht
  obtain ⟨y, v, c⟩ := g.line w r
  exact um_pass (um_symm (c.trans e))
    ((Tab.a q).bounds v (h.mono fun _ i => i _ _))

end
section
variable (g : Player s c f d s.actual ε k) (n : Low d)
include g n

lemma sleeve : Sleeve s k :=
  ⟨⟨g.boat, g.script.hem g.toCarrier n g.collar,
    g.recording.hem g.toCarrier n g.boat.vel_mild⟩, g.printing.quiet⟩

variable {e : ℝ} (cost : arrears ε ≤ e)
include cost

lemma read {w : Stream} {a}
    (j : Heard s f d (pull s.actual w) (Icc a t)) (ht : t ∈ s.rough.span)
    (l : a ∈ Icc s.enter t) : ReadLaw s k w a t e := by
  have q : Rate c f d 1 := by
    intro X x T t A a _ _ _ _
    exact Represents.one.congr (n.mono fun i z => by simp [ratio, Draft.disc, Ticket.discount, z])
  intro x hx
  have b := (g.pay q j ht l hx).trans cost
  have u (v) : pour s.actual 1 v t x (s.g.phase x) =
      shaft s.actual v x (s.g.phase x) := by
    funext; simp [pour, shaft]
  simp only [u, Pi.one_apply, one_smul] at b
  exact b

/-- Attain the setup for the low-mode conclusion.

Use the wind claims separately for front and back laws. In each,
the labels and times used for the wind match are available; this
includes the pivot on both sides. Then apply sampling. -/
lemma visit {i : Invitation} (v : i.Valid s)
    (w : i.Winds s f (fun n => (d n).w)) :
    Visit s k i.front i.back e := by
  refine (g.sleeve n).visit g.toHouse v ?_ ?_
  · intro t ht
    refine g.read n cost ⟨(v.front_read g.toHouse).line.mono
      (Icc_subset_Icc le_rfl ht.2), ?_⟩ (g.warm_rough ht) ⟨le_rfl, ht.1⟩
    intro X x T u r hx h j
    simpa only [Deck.sect, add_zero] using! (w h x hx
      (g.view h r (g.inner hx) Represents.zero).1).1 (j.2.trans ht.2)
  · intro t ht
    refine g.read n cost ⟨(v.back_read g.toHouse).line.mono
      (Icc_subset_Icc g.meet.le ht.2), ?_⟩ (g.tail_rough (g.aft_tail ht))
      ⟨g.enter.trans g.meet.le, ht.1⟩
    intro X x T u r hx h j
    simpa only [Deck.sect, add_zero] using! (w h x hx
      (g.view h r (g.inner hx) Represents.zero).1).2 j.1
end

section
variable {m : 𝓡} {F : 𝓡 → 𝓡}
variable (g : Player s c f d s.muted ε k) (n : Ringing d m)
include g n

lemma solo : Solo s m k :=
  ⟨g.printing, ((by norm_num : (0 : 𝓡) < 2).trans_le n.below).ne',
    fun _ => g.tuned n⟩

omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory] g in
lemma rate (read : Toll.Reads F (fun i => (c i).w)
    (fun i => (f i).a) (fun i => (f i).b)) :
    Rate c f d (dimmer (fun x => F (x 2)) m) := by
  intro X x T t A a r h j l
  refine (read j.1 h.1 (r 2) n.freq ?_ (fun i => (d i).q.tier)).congr ?_
  · filter_upwards [j.2, h.2, l, n.high] with _ u v i w
    exact ⟨u.1, i, v.2, w⟩
  · filter_upwards [n.high] with i hi
    unfold ratio Draft.disc Ticket.discount
    rw [ite_eq_right (show buzz d i ≠ 0 from by omega)]

/-- Attain the setup for the high-mode conclusion (the
special discount; no incoming data). -/
lemma spotlight (rate : Rate c f d (dimmer (fun x => F (x 2)) m))
    (w : Ev i, (d i).w = 0) (a : Ev i, (d i).launch = 0)
    (cost : arrears ε ≤ ember 0.0018)
    (price : ∀ t ∈ s.rough.span, Cargo.Holds s t (fee 899.5) k) :
    Spotlight s m k (fun x => F (x 2)) := by
  have mellow := g.mellow rate
  refine ⟨g.solo n, mellow, price, fun t ht _ hx =>
    ((g.solo n).rest_audible mellow (fun x y h => by funext t a; simp [dimmer, h]) ht).listen
      g.toStagecraft ?_ hx⟩
  intro x hx
  have lo : s.enter ∈ Icc s.enter t := ⟨le_rfl, ht.1⟩
  have e := g.pay rate (heard_zero w) ht lo hx
  rw [add_zero] at e
  exact um_pass (e.trans cost) (um_smul_left (mellow.bound t ht x hx _ lo)
    ((g.cold a x hx).trans cost))

end
end Player

end

/-! ## Coercivity -/

section

variable [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory]

section Setup
omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory]

omit [Params] in
lemma adjust {u v : RepresentativeSequence StaffView} (h : Mimics s f u p) (e : Ev i, u i = v i) :
    Mimics s f v p := by
  intro T t X x B β j r hx b
  obtain ⟨a, k, l⟩ := h j r hx b
  refine ⟨a.congr ?_, k.congr ?_, l.congr ?_⟩ <;> exact e.mono fun _ z => by rw [z]

/-- Common hypotheses for the bookings (coercivity and unit calls).
`House` includes the Col geometry; `Seats` matches it to the real
geometry. `Bonus` includes both RR results. -/
structure Lobby (s : Scene) (c : Cameras)
    (f : RepresentativeSequence Staff) : Prop extends House s where
  seeds : Ev i, (bills i).Ready ∧ (f i).Primed (c i) ∧ Regenerates (c i) (f i)
  chairs : Seats s c f
  bonus : Bonus s c f

namespace Lobby

variable (g : Lobby s c f) (h : Ev i, Booking (c i) (f i) (d i))
variable (tab : Tab (fares d) ε) (pos : 0 < ε)
include g h

lemma raw : Ev i, Raw (c i) (f i) (d i) :=
  (g.seeds.and h).mono fun _ z => ⟨z.2, z.1.1, z.1.2.2⟩

include tab pos

lemma full_seat (n : Low d) : Carrier s c f d s.actual ε := by
  refine ⟨g.toHouse, g.chairs, g.raw h, g.rig, adjust g.chairs.actual ?_, tab, pos⟩
  exact n.mono fun i z => by simp [viewer, Draft.car, Ticket.view, z]

lemma muted_seat [Separated param] (n : Ev i, (d i).q.n ≠ 0) :
    Carrier s c f d s.muted ε := by
  refine ⟨g.toHouse, g.chairs, g.raw h, Cozy.rig (.inr rfl) g.toHouse,
    adjust g.chairs.muted ?_, tab, pos⟩
  exact n.mono fun i z => by simp [viewer, Draft.car, Ticket.view, z]

end Lobby
end Setup

omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
/-- High frequency has an integer Col representative and is in range. -/
lemma ringing (raw : Ev i, Raw (c i) (f i) (d i)) (n : Ev i, buzz d i ≠ 0) :
    ∃ m ∈ cInt, Ringing d m ∧ m ≤ ShearAmplifier.sp 1.28 := by
  have b : Ev i, 2 ≤ buzz d i ∧
      (buzz d i : ℝ) ≤ scalePower (Expo.shear * 1.28) i := by
    filter_upwards [raw, n] with i g z
    obtain ⟨lo, hi⟩ := g.valid.resolve_left z
    have := g.ready
    rw [scalePower, Real.rpow_mul (Scale.pos _).le]
    refine ⟨lo, le_trans (b := (4 : ℝ) * (bills i).M) (by exact_mod_cast hi) ?_⟩
    change _ ≤ (bills i).S ^ _
    spend []
  obtain ⟨m, r⟩ := (poly_iff_represents (X := 𝓡) (x := fun i => (buzz d i : ℝ))).mp
    ⟨_, Growth.of_le_scalePower
      (b.mono fun _ h => by rw [Real.norm_of_nonneg (by positivity)]; exact h.2)⟩
  refine ⟨m, ⟨fun i => buzz d i, ?_⟩, ⟨b.mono (fun _ => And.left), r⟩,
    r.le (represents_cpowN _) (b.mono fun _ => And.right)⟩
  exact r.congr (holds_of_all fun i => by simp)

abbrev tariffs (d : RepresentativeSequence Draft) := fun i => (d i).q.tariff (bills i)

omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
/-- Strict price win in Col beats a breach on a sequence. -/
lemma Player.challenge (g : Player s c f d p ε k)
    (b : Ev i, Breach (c i) (f i) (d i)) {C} (h : Tab (tariffs d) C)
    (e : fee 700 * ε < C)
    (wins : ∀ t ∈ s.rough.span, ∀ x ∈ s.active, ‖k (seat s t x)‖ < C) :
    False := by
  obtain ⟨T, a⟩ := holds_exists.mp (b.mono fun _ l => l.bad)
  obtain ⟨X, a⟩ := holds_exists.mp a
  obtain ⟨j, vu⟩ := holds_and.mp a
  obtain ⟨v, u⟩ := holds_and.mp vu
  obtain ⟨t, ht, r⟩ := g.seats.a.capture_Icc g.seats.b j
  obtain ⟨x, hx, rx⟩ := g.seats.active X v
  obtain ⟨y, z, w⟩ := g.line ⟨r, j⟩ rx
  have l := max_lt (w.trans_lt e) (wins t ht x hx)
  have small : ‖y‖ < C := by
    rw [← sub_add_cancel y (k (seat s t x))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt l
  exact small.not_ge (h.le ((Tab.norm_vec z).scale (show (2 : ℝ) ≠ 0 by norm_num)) u)

namespace Lobby
variable (g : Lobby s c f)
include g

lemma referee_low (b : Ev i, Breach (c i) (f i) (d i)) (n : Low d) : False := by
  have fare : Tab (fares d) (fee 902)⁻¹ :=
    ((Tab.a _).inv (by trop)).congr ((b.and n).mono fun i h => by
      rw [fares, h.1.fare, Ticket.error, ite_eq_left h.2])
  have cost : Tab (tariffs d) (fee 901)⁻¹ :=
    ((Tab.a _).inv (by trop)).congr (n.mono fun i h => by
      rw [tariffs, Ticket.tariff, ite_eq_left h])
  obtain ⟨k, p⟩ := (g.full_seat (b.mono fun _ t => t.booking) fare (by trop) n).play
  have w : Invitation.Winds s f .dark (fun i => (d i).w) := by
    intro T t Y _ x _ _ _
    constructor <;> exact fun _ => VRep.zero.congr (b.mono fun _ h => by simp [h.calm])
  have v := p.visit n le_rfl (i := .dark) trivial w
  have a := (p.sleeve n).launch (p.cold (b.mono fun _ h => h.zero))
  refine p.challenge b cost (by trop) fun t ht _ hx =>
    (Visit.blackout v g.toHouse (by trop) a g.bonus.1 ht _ hx _).trans_lt (by trop)

lemma referee_high (b : Ev i, Breach (c i) (f i) (d i)) (n : Ev i, (d i).q.n ≠ 0) :
    False := by
  have fare : Tab (fares d) (ember 0.002) :=
    (Tab.a_rpow 900 _).congr ((b.and n).mono fun i h => by
      rw [fares, h.1.fare, Ticket.error, ite_eq_right h.2])
  have cost : Tab (tariffs d) (ember 0.001) :=
    (Tab.a_rpow 900 _).congr (n.mono fun i h => by
      rw [tariffs, Ticket.tariff, ite_eq_right h])
  obtain ⟨k, p⟩ := (g.muted_seat (b.mono fun _ t => t.booking) fare (by trop) n).play
  obtain ⟨m, mZ, r, mhi⟩ := ringing p.raw n
  obtain ⟨_, q, z⟩ := g.bonus.2
  have v := p.spotlight r (Player.rate r q)
    (b.mono fun _ h => h.calm) (b.mono fun _ h => h.zero) (by trop)
    (fun _ => p.price (by trop) (b.mono fun _ h => h.price))
  refine p.challenge b cost (by trop) fun _ ht _ hx =>
    (v.extinguish g.toHouse z mZ r.below mhi ht (g.inner hx) _).trans_lt (by trop)

/-- Split according to high or low and apply the corresponding RR. -/
lemma coerces : Ev i, Coerces (c i) (f i) := by
  by_contra e
  obtain ⟨d, b⟩ := holds_exists.mp ((g.seeds.and (holds_not.mpr e)).mono
    fun _ h => @catch_trial _ _ _ h.1.1 h.1.2.1 h.2)
  exact (holds_em (fun i => (d i).q.n = 0)).elim
    (g.referee_low b) (g.referee_high b)

end Lobby

end

/-! ## Honoring the invitations -/

variable [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory]

namespace Player

variable (g : Player s c f d s.actual ε k)
variable {π : RepresentativeSequence Fiber} {l : PacketField} {e : ℝ}
variable (n : Low d) (cost : arrears ε ≤ e) (a : Ev i, (d i).launch = flat (c i) (π i))

include g

omit [Separated param] [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
lemma enters (r : VRep X x) (hx : x ∈ s.g.W) :
    VRep (fun i => (c i).e (X i)) (cutAt s s.enter 0 s.actual.Y x) ∧
    MRep (fun i => de (c i) (X i)) (cutAt s s.enter 0 s.actual.F x) := by
  obtain ⟨y, v, _⟩ := g.seats.actual g.first r hx Represents.zero
  refine ⟨y.congr ?_, v.congr ?_⟩
  · filter_upwards [g.seats.workspace r hx, g.raw] with i x0 h
    change (f i).y _ _ = _
    rw [← fwd h.woven.panel (big h.ok x0)]
    change (f i).Y₀ _ _ = _
    rw [h.woven.initial]; rfl
  · exact ((g.seats.workspace r hx).and g.raw).mono fun _ h =>
      startF h.2.toPrimed (big h.2.ok h.1)

include a

section
include n cost

/-- A launch match with a model role pays for the opening of
a difference comparison. -/
lemma preview {w} (j : Invitation.Previews s π l) (ht : s.enter ≤ t)
    (h : Invitation.Role s t l w) : Launch s (k - l) e := by
  refine (g.sleeve n).compare h ht fun x hx => ?_
  obtain ⟨X, r⟩ := VRep.exists_rep x
  have hw := g.inner hx
  obtain ⟨y, v⟩ := g.enters r hw
  have z := j y
  have u := g.rig.float (g.span g.first)
  change VRep _ (Cargo.slice s s.actual l s.enter 0 _) at z
  rw [u.at_slice _ _ hw] at z
  have m := v.transp.apply z
  simp only [cutAt, address, add_zero, ← u.redress _ hw] at m
  refine (g.open_at r hw (m.congr ?_)).trans cost
  filter_upwards [a] with i w
  rw [w]
  rfl

lemma dark (h : Ev i, π i = 0) : Launch s k e := by
  refine (g.sleeve n).launch fun _ hx => (g.cold ?_ _ hx).trans cost
  filter_upwards [a, h] with i r z
  rw [r, z]; funext; simp [flat]

end

variable (tiny : Ev i, fares d i ≤ ((bills i).a 997)⁻¹)
include tiny

omit [ImpulseTheory] [NearlyInternal.ColKernelTheory] in
/-- Price echo at launch through a single snapshot. Need probe
oscillation as well as amplitude. -/
lemma echo (h : Invitation.Launches s c π .echo) :
    First s k (fee 880.3) := by
  obtain ⟨U, v⟩ := g.frame g.first
  have gleam : Ev i, Gleam (bills i) (U i (f i).a) ((bills i).a 880.19) := by
    filter_upwards [a, g.raw, h, tiny, v.snapshot] with i l b j fee z
    have := b.ready
    exact gleam_proxy b.toBooking fee j l z.1 z.2
  intro x _
  obtain ⟨X, r⟩ := VRep.exists_rep x
  let Y θ := reprSeq (θ - s.g.phase x)
  have y θ : VRep (fun i => U i (f i).a (X i, Y θ i)) (k (s.enter, x, θ)) := by
    simpa using v.traces r (represents_reprSeq (θ - s.g.phase x))
  refine Duo.mono (C := fee 880.19) ⟨fun θ => (Tab.a _).bounds (y θ)
    (gleam.mono fun _ b => b.cost _), ?_⟩ (by trop)
  intro θ ξ
  have z := v.traces r ((represents_reprSeq (θ - s.g.phase x)).add
    (unit_shift (represents_reprSeq ξ) probe))
  rw [← add_assoc, add_sub_cancel] at z
  refine Tab.bounds (U := fun i => (bills i).a 880.19 / √(bills i).G) ?_ (z.sub (y θ))
    (gleam.mono fun i b => b.osc (reprSeq ξ i) (X i, Y θ i))
  simp only [pool, Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact (Tab.a _).mul ((Tab.a_rpow 900 _).inv (by trop))

include n cost

lemma invite {i : Invitation} (v : i.Valid s) (u : Invitation.Launches s c π i) :
    Start s k e i := by
  cases i with
  | known =>
    exact g.preview n cost a u g.rough.long.le (Invitation.Known.role v)
  | cast =>
    exact g.preview n cost a u (g.enter.trans g.meet.le) (Invitation.Actor.role v)
  | echo => exact g.echo a tiny u
  | _ => exact g.dark n cost a u

end Player

namespace Lobby

variable (g : Lobby s c f)
variable {W : RepresentativeSequence ℝ} {U : ℝ}
  {π : RepresentativeSequence Fiber} {w m : RepresentativeSequence WallField}
include g

/-- Issue the matching forecast. Here `U` is the voucher
size in valuation norm. -/
lemma collect (r : Tab W U)
    (l : Ev i, Loaded (c i) (f i) (W i) (π i) (w i) (m i))
    {α : Invitation} (v : α.Granted s c f π w) :
    ∃ M, Forecast s α (voucher U) M ∧ Matches f m (voucher U) M := by
  have cash : fee 997 ≤ U :=
    (Tab.a _).le r ((g.seeds.and l).mono fun i z => by
      have := z.1.1
      spend [z.2.cash])
  -- Voucher polynomial-sized ⇒ book the loaded call with its error.
  obtain ⟨j, h⟩ := holds_exists.mp (((g.seeds.and l).and
    (poly_le_x (q := 0.05) r.poly (by norm_num))).mono fun i t =>
      @book_load _ _ _ t.1.1.1 _ _ _ _ t.1.1.2.1 t.1.2 ((le_abs_self _).trans t.2))
  obtain ⟨u, h⟩ := holds_exists.mp h
  let d := fun i => load (c i) (f i) (W i) (π i) (w i) (m i) (j i) (u i)

  have n : Low d := holds_of_all fun _ => rfl
  obtain ⟨k, p⟩ :=
    (g.full_seat (d := d) h ((r.pow 8).inv (by trop [cash])) (by trop [cash]) n).play

  have tiny : Ev i, fares d i ≤ ((bills i).a 997)⁻¹ := by
    filter_upwards [g.seeds, l] with i h l'
    have := h.1
    change (W i ^ 8)⁻¹ ≤ _
    spend [l'.cash]
  have cost : arrears (U ^ 8)⁻¹ ≤ due U := by trop [cash]
  -- We meet the low-mode pricing hypotheses ...
  have pay : Paid s k U α :=
    ⟨p.visit n cost v.valid v.winds, v.valid, cash,
      p.invite n cost (holds_of_all fun _ => rfl) tiny v.valid v.launches,
      fun _ ht => (p.sleeve n).quiet _ (p.warm_rough ht)⟩

  -- ... so get the forecast approximating our slice mass
  -- at actual phase, which in turn matches real mass.
  obtain ⟨M, F, e⟩ := pay.collected g.toHouse g.bonus.1
  refine ⟨_, F, ?_⟩
  intro T t Y y ht ry
  exact (((p.relief ht).mass p ry).mono (by trop [cash])).shift (e t (p.span ht) y)

lemma pilots : Pilots s c f :=
  ⟨g.coerces, fun _ _ r _ _ _ h _ => g.collect ⟨_, r, rfl⟩ h⟩

end Lobby

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
