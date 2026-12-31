module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.Loop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorContrast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Comparison with actual optical normalization

* Nimbus: The equation for the odd part and the two bootstraps
* Pendulum: The normal response
* Hatch: The tide split
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Nimbus: The equation for the odd part and the two bootstraps

This is part of separating the two photon-manifold crossings after
adding the tide. Compare normalized generators and work on the target
side of the stationary chart. Project onto the latitude-odd part.

* Coercivity helpers on the circle, in the stationary launch window.
* `shadow`: odd part of the generator variation as a function of
  stationary target coordinates. Linearized advection for this field,
  through one derivative at the foot. The counterterm drops out
  (it is even on the foot and has zero normal jet).
* `Song`: conditions on a trial normal jet.
* Tangential bootstrap. The clock (round) and yaw (axial) terms sum
  to a small right hand side; show each is small. Given a bound on
  the round term, the yaw term has little variation around a round
  orbit. For this use width in longitude to differentiate the round
  term. Use that the round term has zero mean.
* Normal bootstrap. Here the normal system at the stationary
  normalization is close to a hyperbolic pair transported round
  the circle. Again, axial differentiation is cheap compared to its
  coefficient.
* Consequences: precision of tangential motion (`whisk`, `axial`;
  note the small divisor cost), accuracy of the trial normal
  terms (`normal`).
-/

section
open scoped Ultra.Auction

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Chart

open Aria (note quiet)
open Weave (size)
variable [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound]
    [Aria.Sound] [ArcTheory] [ElemTheory]

abbrev Foot (p : ℝ) (f : FieldK) :=
  ∀ ⦃z : TS K⦄, office.Deep z → z.foot = z → Price p (f z)

/-- A slow periodic field. -/
structure Cloud (p : ℝ) (f : FieldK) : Prop extends Fringe office.deep p f where
  seam : Seam office.deep.s f

abbrev whirl (f : FieldK) (z : TS K) := difZ f z z.U

abbrev whirlZ (f : FieldK) (z : TS K) := difZ f z Z

variable {p q r : ℝ} {f g : FieldK} {z : TS K}

namespace Cloud

section

omit [ElemTheory]

theorem ofShift (h : Fringe office.deep p f)
    (l : ∀ z : TS K, office.Deep z → f (z + slide 0 Tor.lap) = f z) : Cloud p f :=
      ⟨h, shift_law.mpr (fun _ hz _ => l _ hz)⟩

theorem const {c : K} (h : Price p c) : Cloud p (fun _ => c) := ofShift (.const h) (fun _ _ => rfl)

theorem mono (h : Cloud p f) (l : q ≤ p) : Cloud q f := ⟨h.toFringe.mono l, h.seam⟩

theorem shift (h : Cloud p f) (hz : office.Deep z) : f (z + slide 0 Tor.lap) = f z :=
  shift_law.mp h.seam hz (hz.drift (slide_drift ..))

theorem cong (h : Cloud p f) (e : ∀ z, office.Deep z → f z = g z) : Cloud p g :=
  ⟨h.toFringe.congr (fun _ => e _), h.seam.congr (fun _ => e _)⟩

theorem add (h : Cloud p f) (k : Cloud p g) : Cloud p (fun z => f z + g z) := ofShift
    (h.toFringe.add k.toFringe) (by intro z hz; rw [h.shift hz, k.shift hz])

theorem sub (h : Cloud p f) (k : Cloud p g) : Cloud p (fun z => f z - g z) := ofShift
    (h.toFringe.sub k.toFringe) (by intro z hz; rw [h.shift hz, k.shift hz])

theorem mul (h : Cloud p f) (k : Cloud q g) : Cloud (p + q) (fun z => f z * g z) := ofShift
    (h.toFringe.mul k.toFringe) (by intro z hz; rw [h.shift hz, k.shift hz])

end

theorem hol (h : Cloud p f) (hz : office.Deep z) : HolAt f z := h.toFringe.holAt office.cozy hz

theorem diff (h : Cloud p f) {v : TS K} (k : Price 0 v) : Cloud (p - W) (part v f) :=
  ofShift (h.toFringe.diff office.cozy k) (by
    intro z hz; apply difZ_congr_line; filter_upwards [near_page hz v] with x hx
    rw [add_right_comm, h.shift hx])

end Cloud

theorem whirl_ok (h : Fringe office.deep p f) : Fringe office.deep (p - W) (whirl f) :=
  (h.diff_var office.cozy Ticket.U_ok).mono (show p - W ≤ p + 0 - W by price [])

theorem axial_price (h : Fringe office.deep p f) (k : Foot q f) :
    Foot (q - Tor.lambda) (whirlZ f) := by
  have j : Fringe office.deep q (base f) :=
    (h.comp office.foot).reprice (fun _ hz => k (office.foot.maps hz) rfl)
  intro z hz e
  have b : difZ (base f) z Z = difZ f z Z := by
    rw [← e]
    apply difZ_congr_line
    filter_upwards with x
    unfold base
    congr 1
    apply TS.same<;>simp [foot, Z, TS.of]
  unfold whirlZ; exact b ▸ ((j.lon office.cozy).price hz)

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ElemTheory] in
theorem whirl_comm (h : HolAt f z) : whirlZ (whirl f) z = whirl (whirlZ f) z := by
  unfold whirl whirlZ
  rw [h.difZ_comm z.U Z]
  apply difZ_congr_line
  filter_upwards with x
  have q : (z + x • Z).U = z.U := by
    have d : gradTS I (z + x • Z) = gradTS I z := gradTS_shift
      (by filter_upwards with y; simp [I, Z, TS.of])
    unfold U ham
    rw [d]
  rw [q]

open Tor.Bowl

abbrev gyrate (z : TS K) := Axis.round.turn z

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem gyrate_foot (e : z.foot = z) (x : K) :
    (gyrate z x).foot = gyrate z x := by rw [gyrate, Axis.foot, e]

abbrev fogged (k : K → K) (f : FieldK) (z : TS K) := Axis.round.conv k f z

theorem hazy (h : Fringe office.deep p f) (hz : office.Deep z) :
    LiftsOn (fun t => f (gyrate z t)) circle.set :=
  (office.track h .round hz).lift.mono (subset_univ _)

section
variable [IntegrationTheory]

theorem Cloud.parts (h : Cloud p f) (hz : office.Deep z) {k l : K → K} {a : K}
    (m : Mild k) (n : Mild l)
    (d : ∀ t ∈ circle.set, HasDifZ k t 1 (a * l t)) :
    a * fogged l f z + fogged k (whirl f) z = (k Tor.lap - k 0) * f z := by
  have b := Bowl.parts m n d (hazy h.toFringe hz) (hazy (whirl_ok h.toFringe) hz)
    (fun t _ => (Axis.slope .round hz.crown t).comp (h.hol (hz.turn ..)))
    (by rw [gyrate, Axis.zero _ hz.crown, Seam.lap_turn h.seam hz])
  rw [gyrate, Axis.zero _ hz.crown] at b
  exact b

variable [GenericTheory]

theorem coil (h : Fringe office.deep p f) (j : Fringe office.deep q g) (hz : office.Deep z)
    {k : K → K} {a b : K} (m : Mild k)
    (w : ∀ t : K, Price r (a * f (gyrate z t) + b * g (gyrate z t))) :
    Price r (a * fogged k f z + b * fogged k g z) := by
  unfold fogged Axis.conv Bowl.apply
  rw [← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add]
  refine (price_integralZ_finite circle_mass
    (((LiftsOn.const a).mul (m.lift.mul (hazy h hz))).add
      ((LiftsOn.const b).mul (m.lift.mul (hazy j hz))))
    (q := r) (fun t ht => ?_)).mono (zero_add _).ge
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  exact ((m.price t ht).mul (w t)).mono (zero_add _).ge

theorem Cloud.resolvent (h : Cloud p f) {σ : K} (a : σ ^ 2 = 1)
    (w : Foot q (fun z => whirl f z + σ * f z)) : Foot q f := by
  intro z hz e
  have b := h.parts hz (mild_wave a) (mild_wave a) (fun _ => wave_slope a)
  have d := coil (whirl_ok h.toFringe) h.toFringe hz (mild_wave a) (a := 1) (b := σ) (r := q)
    (fun t => by rw [one_mul]; exact w (hz.turn ..) (gyrate_foot e t))
  rw [one_mul, add_comm, b, wave_bc a, neg_one_mul] at d
  exact neg_neg (f z) ▸ d.neg

theorem Cloud.oscillation (h : Cloud p f) (j : Cloud q g) (hz : office.Deep z) {a b : K}
    (w : ∀ t, Price r (a * f (gyrate z t) + b * whirl g (gyrate z t)))
    (u : ∀ t, Price r (a * whirl f (gyrate z t))) :
    Price r (a * f z) := by
  have s := j.parts hz mild_avg mild_avg (a := 0) (fun _ _ => by rw [zero_mul]; exact .const _)
  rw [zero_mul, zero_add, show avg Tor.lap = avg 0 from rfl, sub_self, zero_mul] at s
  have m := coil h.toFringe (whirl_ok j.toFringe) hz mild_avg w
  rw [s, mul_zero, add_zero] at m
  have n := coil (whirl_ok h.toFringe) h.toFringe hz mild_primitive (a := a) (b := 0) (r := r)
    (fun t => by rw [zero_mul, add_zero]; exact u t)
  rw [zero_mul, add_zero] at n
  have v := h.parts hz mild_primitive mild_avg (a := -1)
    (fun t _ => by rw [neg_one_mul]; exact primitive_slope t)
  rw [primitive_bc] at v
  convert m.sub n using 1
  rw [← mul_sub]
  congr 1
  karith [v]
end

omit [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound]
    [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem climb {P : ℝ → Prop} (d : 0 < r) (l : p ≤ q) (h : P p)
    (s : ∀ x y : ℝ, P x → y ≤ q → y ≤ x + r → P y) : P q := by
  have u (n : ℕ) : P (min q (p + n • r)) := by
    induction n with
    | zero => simpa [min_eq_right l]
    | succ n ih =>
      apply s _ _ ih (min_le_left ..)
      rw [succ_nsmul, ← add_assoc, ← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right d.le) le_rfl
  obtain ⟨n, e⟩ := Archimedean.arch (q - p) d
  simpa only [min_eq_left (show q ≤ p + n • r by linarith)] using u n

/-! ### Odd part under latitude reflection -/

def half (f : FieldK) (z : TS K) : K := 2⁻¹ * (f z - f (flicker.act z))

omit [ElemTheory] in
theorem flicker_map {i j} : (office.pool i j).Map (office.pool i j) flicker.act := by
  have a := office.fee (m := i) (j := j)
  refine Fee.map ⟨⟨a.rad.congr (fun _ _ => (flicker.r_act _).symm),
    a.y.neg.congr (fun _ _ => by simp [Motion.y_act, flicker]), Light.pi (fun i => ?_)⟩,
    a.t.congr (fun _ _ => by simp [Motion.t_act, flicker]),
    a.lon.congr (fun _ _ => by simp [Motion.φ_act, flicker])⟩ (fun _ => latFlip)
  fin_cases i
  · exact (a.p.apply 0).congr (fun _ _ => by simp [Motion.pφ_act, flicker])
  · exact (a.p.apply 1).congr (fun _ _ => by simp [Motion.pr_act, flicker])
  · exact (a.p.apply 2).neg.congr (fun _ _ => by simp [Motion.py_act, flicker])

omit [ElemTheory] in
theorem half_ok {i j} (h : Fringe (office.pool i j) p f) : Fringe (office.pool i j) p (half f) :=
  (h.sub (h.comp flicker_map)).scaleK (by zprice [])

omit [ElemTheory] in
theorem Cloud.odd (h : Cloud p f) : Cloud p (half f) :=
  ofShift (half_ok h.toFringe) (fun _ hz => by
    rw [half, half, h.shift hz, flicker.act_add,
      show flicker.lin (slide 0 Tor.lap) = slide 0 Tor.lap by
      apply TS.same <;> simp [Motion.lin, Motion.sx, flicker, slide],
      h.shift (latFlip hz)])

theorem half_dif {i j} (h : Fringe (office.pool i j) p f) (hz : office.At i j z) (v : TS K) :
    difZ (half f) z v = 2⁻¹ * (difZ f z v - difZ f (flicker.act z) (flicker.lin v)) := by
  unfold half
  rw [difZ_times]
  rw [(((h.holAt office.cozy hz).hasDifZ v).sub
    ((flicker.hasDifZ_act z v).comp (h.holAt office.cozy (latFlip hz)))).difZ]

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem Ticket.repeatA {g e l b π} (h : Ticket g e l b π) (z : TS K) :
    b.A (z + slide 0 Tor.lap) = b.A z :=
  rehom_shift (slide_drift ..) (h.cargo.face.tile ⟨.zero, .vec3 (.self _) .zero .zero, .zero⟩) z

/-! ### Linear equation for the normalized odd part -/

open Tor.Contrast

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem space : Space page := ⟨room (show (-3 : K) + _ ≤ -1 by karith)⟩
variable [Chart] [Registered] [OK] [Actual] [Actual.OK]

omit [Registered] [OK] [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem present : Ticket Aria.sky (-3) 0.001 Actual.pact Actual.proj :=
  ⟨space.now, room (by karith)⟩

def shadow := half B

def stainOdd := half Contrast.M

omit [Registered] [Actual] [Actual.OK] in
theorem anchor_eq (h : office.Deep z) : anchor z = Chart.proj z := (past.seat h).symm

theorem B_cloud : Cloud dull B := Cloud.ofShift space.b_ok (by
  intro z hz
  have hz' : office.Deep (z + slide 0 Tor.lap) := hz.drift (slide_drift ..)
  have e := old_proj_act (Motion.shift 0 Tor.lap) hz (by rwa [Motion.act_shift])
  rw [Motion.act_shift, Motion.act_shift] at e
  rw [B, B, anchor_eq hz', anchor_eq hz, e]
  simp [deltaA, past.repeatA, present.repeatA])

theorem shadow_ok : Cloud dull shadow := B_cloud.odd

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]
    [ElemTheory] [Registered] [OK] [Actual.OK] in
theorem half_h : half deltaH = fun z => massSq⁻¹ * half (Actual.pact.Q - pact.Q) z := by
  funext z
  simp only [half, deltaH, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Booth.target,
    flicker.t_act, flicker.I_act, flicker.c_act]
  rw [show flicker.e = 1 from rfl, show flicker.l = 1 from rfl, show flicker.t = 0 from rfl]
  simp only [one_mul, add_zero]
  karith

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]
    [ElemTheory] [Registered] [OK] [Actual.OK] in
theorem foot_h (e : z.foot = z) : half deltaH z = 0 := by
  rw [half_h]
  dsimp only; rw [← e, half, ← flicker.foot_act]
  simp [Testament.Q, clean_foot]

omit [Registered] in
theorem foot_h_dif (h : office.Deep z) (e : z.foot = z)
    (v : TS K) : difZ (half deltaH) z v = 0 := by
  have a {w} (j : office.Deep w) (d : w.foot = w) (x : TS K) :
    difZ (Actual.pact.Q - pact.Q) w x = 0 := by
    rw [Pi.sub_def, (present.tempo.q j.crown).difZ_sub (past.tempo.q j.crown),
      present.tempo.flat j.crown d, past.tempo.flat j.crown d, sub_self]
  rw [half_h, difZ_times, half_dif space.q_close h, a h e,
    a (latFlip h) (by rw [flicker.foot_act, e])]
  simp

theorem odd_advect (h : office.Deep z) : advect pact.H shadow z = half (advect pact.H B) z := by
  have a : tick + ham pact.H (flicker.act z) = flicker.lin (tick + ham pact.H z) := by
    rw [flicker.lin_add, flicker.lin_tick,
      (deep_link _ h (latFlip h)).ham, show flicker.e = 1 from rfl,
      one_smul, one_smul]
  rw [advect, shadow, half_dif space.b_ok h, ← a]
  rfl

omit [Actual.OK] in
theorem whisper_cast (h : office.Hole z) : shadow (z.castTo pact.A) = half deltaA z := by
  rw [shadow, half, half, space.cast h, ← (flat_link _ (to_flat h) (to_flat (latFlip h))).cast,
    space.cast (latFlip h)]

variable [Silo.Warden.LowTheory]

theorem murmur :
    Fringe office.deep (s 800) (stainOdd + advect pact.H shadow - half deltaH) :=
  (half_ok space.error_ok).congr (fun _ h => by
    rw [Pi.sub_apply, Pi.add_apply, odd_advect h]
    simp only [stainOdd, half, Contrast.error, Pi.add_apply, Pi.sub_apply]
    karith)

omit [Registered] [Actual] [Actual.OK] in
theorem stain_ok : Fringe office.deep 0 stainOdd := half_ok space.m_ok

attribute [scoped price_rule Aria.quiet] Aria.quiet.eq_def
attribute [scoped price_rule Aria.note] Aria.note.eq_def

theorem murmur_at (h : office.Deep z) (e : z.foot = z) : Price quiet
    (stainOdd z + difZ shadow z (pact.orbit z)) := by
  have a := murmur.price h
  rw [Pi.sub_apply, Pi.add_apply, foot_h e, sub_zero, past.tempo.advect_base h.crown e] at a
  exact a.mono (by price [])

theorem murmur_dif (h : office.Deep z) (e : z.foot = z) {v : TS K} (k : Price 0 v) :
    Price quiet (difZ stainOdd z v + difZ (advect pact.H shadow) z v) := by
  have a := (murmur.diff office.cozy k).price h
  have d := (((stain_ok.holAt office.cozy h).hasDifZ v).add
    ((holAt_advect (past.tempo.target h.crown) (shadow_ok.hol h)).hasDifZ v)).sub
    (((half_ok space.h_ok).holAt office.cozy h).hasDifZ v)
  rw [foot_h_dif h e v, sub_zero] at d
  rw [← d.difZ]
  exact a.mono (show _ ≤ (s 800 : ℝ) - W by price [])

abbrev rate (z : TS K) := pact.roundRate (z.1, z.c)

abbrev swirl (z : TS K) := pact.yawRate (z.1, z.c)

abbrev bass (z : TS K) := z.I * (1 / 3)

abbrev high (z : TS K) := 3 / z.I

abbrev gain : ℝ := s 280

omit [Registered] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem rate_exact (h : office.Deep z) : ExactPrice 0 (rate z) :=
  by zprice [past.rate.price h, nu_exact]

omit [ElemTheory] [Chart] [Registered] [OK] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem bass_exact (h : office.Deep z) : ExactPrice 0 (bass z) :=
  by unfold bass; zprice [h.crown.I_exact]

omit [ElemTheory] [Chart] [Registered] [OK] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem high_exact (h : office.Deep z) : ExactPrice 0 (high z) :=
  by unfold high; zprice [h.crown.I_exact]

omit [Registered] [OK] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem hand (h : Fringe office.deep p f) (l : -(s 500 : ℝ) ≤ p) (hz : office.Deep z) :
    Price quiet (difZ f z (pact.orbit z) - (rate z * whirl f z + swirl z * whirlZ f z)) := by
  have g := h.holAt office.cozy hz
  rw [Booth.orbit, g.difZ_dir_add, g.difZ_dir_add, g.difZ_dir_smul, g.difZ_dir_smul,
    smul_eq_mul, smul_eq_mul, add_assoc]
  unfold rate swirl whirl whirlZ
  rw [add_sub_cancel_right]
  exact ((h.tick office.cozy).price hz).mono (show _ ≤ p - longRate by price [l])

/-- Trial normal terms responding to the tide-odd metric forcing.
We use the actual stationary clock (equal to ν up to negligible errors). -/
structure Song (u v : FieldK) : Prop where
  x : Cloud note u
  y : Cloud note v
  hum : Foot quiet stainOdd
  pluck : Foot quiet (fun z => dr stainOdd z + rate z * (whirl u z + bass z * v z))
  strum : Foot quiet (fun z => dpRad stainOdd z + rate z * (whirl v z + high z * u z))

/-! ### Tangential -/

namespace Song

variable {u v : FieldK} (k : Song u v)
include k

theorem touch : Foot quiet (fun z => rate z * whirl shadow z + swirl z * whirlZ shadow z) := by
  intro z h e
  zprice [k.hum h e, murmur_at h e, hand shadow_ok.toFringe (by price []) h]

section
variable [IntegrationTheory] [GenericTheory]

theorem loop (h : office.Deep z) (e : z.foot = z) (a : Foot p (whirl shadow))
    (l : q ≤ quiet) (s : q ≤ p + gain) :
    Price q (swirl z * whirlZ shadow z) := by
  have f := whirl_ok shadow_ok.toFringe
  have j : Cloud (dull - W) (whirlZ shadow) := shadow_ok.diff Ticket.Z_ok
  apply j.oscillation shadow_ok h (b := rate z)
  · intro t
    have c := (k.touch (h.turn .round t) (gyrate_foot e t)).mono l
    dsimp only [rate, swirl, Axis.turn] at c
    rw [h.crown.c_rotor, add_comm] at c
    exact c
  · intro t
    rw [← whirl_comm (shadow_ok.hol (h.turn ..))]
    zprice [past.spin.price h, axial_price f a (h.turn .round t) (gyrate_foot e t), s]

theorem whisk : Foot quiet (whirl shadow) := by
  apply climb (P := fun x => Foot x (whirl shadow)) (show 0 < gain by price [])
    (show dull - W ≤ quiet by price [])
    (fun _ h _ => (whirl_ok shadow_ok.toFringe).price h)
  intro x y a l s z h e
  zprice [k.loop h e a l s, (k.touch h e).mono l, rate_exact h]

theorem axial : Foot (quiet - S) (whirlZ shadow) := by
  intro z h e
  have x := k.whisk h e
  have u : swirl z ≠ 0 := (past.spin_pos h).ne'
  zprice [u, past.inv_spin.price h, x, rate_exact h, k.touch h e]

end
end Song

/-! ### Hyperbolic pair -/

section

omit [Chart] [Registered] [OK] [Actual] [Actual.OK] [Silo.Warden.LowTheory]

theorem bass_cloud : Cloud 0 bass := by
  have i : Cloud 0 I := Cloud.ofShift office.I.fringe (by intro z _; simp [I, slide])
  exact (i.mul (Cloud.const (show Price 0 (1 / 3 : K) by zprice []))).mono (by price [])

theorem d_bass (h : office.Deep z) : HasDifZ bass z z.U 0 := by
  exact (((h.crown.holAt_I.hasDifZ z.U).mul (.const _))).congr_value (by rw [h.crown.dI_U]; simp)

variable [IntegrationTheory] [GenericTheory]

theorem duet (a : Cloud p f) (b : Cloud p g)
    (u : Foot q (fun z => whirl f z + bass z * g z))
      (v : Foot q (fun z => whirl g z + high z * f z)) :
    Foot q f ∧ Foot q g := by
  have t (σ : K) (s : σ ^ 2 = 1) : Foot q (fun z => f z + σ * (bass z * g z)) := by
    have w : Price 0 σ := by rcases sq_eq_one_iff.mp s with rfl|rfl<;>zprice []
    apply (a.add (((Cloud.const w).mul (bass_cloud.mul b)).mono (by price []))).resolvent s
    intro z h e
    have r : high z * bass z = 1 := by
      unfold high bass; have l := h.crown.I_pos; field_simp
    dsimp only [whirl]
    rw [(((a.hol h).hasDifZ z.U).add
      ((HasDifZ.const _).mul ((d_bass h).mul ((b.hol h).hasDifZ z.U)))).difZ]
    suffices Price q ((whirl f z + bass z * g z) + σ * bass z * (whirl g z + high z * f z)) by
      convert this using 1
      unfold whirl
      karith [r * (σ * f z), s * (bass z * g z)]
    zprice [u h e, v h e, bass_exact h, w]
  constructor
  · intro z h e
    have y : Price q (2 * f z) := by
      convert (t 1 (by simp) h e).add (t (-1) (by simp) h e) using 1
      karith
    zprice [y]
  · intro z h e
    have y : Price q (2 * bass z * g z) := by
      convert (t 1 (by simp) h e).sub (t (-1) (by simp) h e) using 1
      karith
    zprice [y, bass_exact h]
end

abbrev rumble := dr shadow

abbrev plink := dpRad shadow

abbrev lowPay := dull - W

omit [Silo.Warden.LowTheory] in
theorem rumble_ok : Cloud lowPay rumble := shadow_ok.diff (price_ex 1)

omit [Silo.Warden.LowTheory] in
theorem plink_ok : Cloud lowPay plink := shadow_ok.diff (price_ep 1)

omit [Registered] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
/-- Improve one equation at a time. The coefficients D and C
express the actual stationary normal variational system.
Off-diagonal C is approximated by rate·lead; D is small.
A priori foot bounds let us discard the slow derivatives
(linewise Cauchy in longitude) at this step. -/
theorem play_note {u v : FieldK} {D C lead source : K} (h : office.Deep z) (e : z.foot = z)
    (l : q ≤ quiet) (a : Foot (q - gain) f) (b : Foot (q - gain) g)
    (m : Cloud lowPay f) (n : Cloud note u)
    (eq : Price quiet (source + (difZ f z (pact.orbit z) + (f z * D + g z * C))))
    (trial : Price quiet (source + rate z * (whirl u z + lead * v z)))
    (d : Price gain D) (c : Price gain (C - rate z * lead)) :
    Price q (whirl (fun z => f z - u z) z + lead * (g z - v z)) := by
  let A := whirl (fun z => f z - u z) z + lead * (g z - v z)
  change Price q A
  suffices Price q (rate z * A) by zprice [this, rate_exact h]
  let T := difZ f z (pact.orbit z) - (rate z * whirl f z + swirl z * whirlZ f z)
  have y : Price quiet T := hand m.toFringe (by price []) h
  suffices Price q ((source + (difZ f z (pact.orbit z) + (f z * D + g z * C))) -
    (source + rate z * (whirl u z + lead * v z)) - T - swirl z * whirlZ f z - f z * D - g z *
      (C - rate z * lead)) by
    convert this using 1
    unfold A T whirl
    rw [(m.hol h).difZ_sub (n.hol h)]
    karith
  zprice [eq, trial, y, l, a h e, b h e, d, c, past.spin.price h, axial_price m.toFringe a h e]

omit [Registered] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem rr_coefficient (h : office.Deep z) : Price gain (-rr pact.Q z - rate z * bass z) := by
  have r : Price (s 299) (rr pact.Q z - -nu * bass z) :=
    by simpa [bass, div_eq_mul_inv] using past.rr_est h
  rw [show -rr pact.Q z - rate z * bass z = -(rr pact.Q z - -nu * bass z) -
    (rate z - nu) * bass z by karith]
  zprice [r, past.rate.price h, bass_exact h]

omit [Registered] [Actual] [Actual.OK] [Silo.Warden.LowTheory] in
theorem pp_coefficient (h : office.Deep z) : Price gain (pp pact.Q z - rate z * high z) := by
  rw [show pp pact.Q z - rate z * high z =
    (pp pact.Q z - nu * high z) - (rate z - nu) * high z by karith]
  zprice [past.pp_est h, past.rate.price h, high_exact h]

variable [IntegrationTheory] [GenericTheory]

theorem Song.normal {u v : FieldK} (k : Song u v) :
    Foot quiet (fun z => rumble z - u z) ∧ Foot quiet (fun z => plink z - v z) := by
  have m := rumble_ok.sub (k.x.mono (by price []))
  have n := plink_ok.sub (k.y.mono (by price []))
  apply climb (show 0 < gain by price []) (show lowPay ≤ quiet by price [])
    (P := fun p => Foot p (fun z => rumble z - u z) ∧ Foot p (fun z => plink z - v z))
    ⟨fun _ h _ => m.price h, fun _ h _ => n.price h⟩
  intro p r t l i
  have a : Foot (r - gain) rumble := by
    intro z h e; zprice [t.1 h e, k.x.price h, l, i]
  have b : Foot (r - gain) plink := by
    intro z h e; zprice [t.2 h e, k.y.price h, l, i]
  apply duet m n
  · intro z h e
    refine play_note h e l a b rumble_ok k.x ?_ (k.pluck h e)
      ((past.rp_est h).mono (by price [])) (rr_coefficient h)
    have d : Price quiet (dr stainOdd z + dr (advect pact.H shadow) z) :=
      murmur_dif h e (price_ex 1)
    rw [past.tempo.dr_advect h.crown e (shadow_ok.hol h)] at d
    rw [mul_neg, ← sub_eq_add_neg]; exact d
  · intro z h e
    refine play_note h e l b a plink_ok k.y ?_ (k.strum h e)
      (((past.rp_est h).mono (by price [])).neg) (pp_coefficient h)
    have d : Price quiet (dpRad stainOdd z + dpRad (advect pact.H shadow) z) :=
      murmur_dif h e (price_ep 1)
    rw [past.tempo.dp_advect h.crown e (shadow_ok.hol h)] at d
    rw [mul_neg, neg_add_eq_sub]; exact d

end

/-!
## Pendulum: The normal response

* Gym: Cartesian motion identities. The unit position `face` follows
  a great circle in the round flow; its derivative is `sprint`.
  `lance` is an exact model photon with these data.
* On that great circle: metric tide signal on the position (`pedal`)
  and on the velocity (`chord`). The two combinations 7P+2C and
  5P+4C are related by applying (1−whirl²) to the latter, where
  whirl is the round derivative. Thus we get an explicit oscillation
  in each normal component. This gives a trial response (`Song`)
  provided the source agrees at the foot (`SoundCheck`).
* Parity. Using reflection of the stationary metric and antipodal
  symmetry of the new metric identifies the latitude-odd source
  with the one built from the odd metric variation.
* Its differential at the station. The one surviving term is the
  radial derivative on the model photon. Thus we discern forcing in
  the normal, not the tangential equation. No rates for higher
  derivatives of the metric mode are necessary in this comparison.
* `Loudspeaker.plays` concludes the source comparison and allows
  us to apply both bootstrap estimates to this response.
-/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Chart

open Aria (note quiet)
open Weave (size)
variable [Request] [Design] [Block]

def east(φ : K) : KV 3 := vec3 (-K.sin φ) (K.cos φ) 0

def levelRay (φ : K) : KV 3 := vec3 (K.cos φ) (K.sin φ) 0

def pole : KV 3 := vec3 0 0 1

def face (z : TS K) : KV 3 := K.cos (lat z) • levelRay (lon z) + z.u • pole

def meridian (z : TS K) : KV 3 := -z.u • levelRay (lon z) + K.cos (lat z) • pole

def vee (z : TS K) := -z.c / K.cos (lat z)

def zip (z : TS K) := z.v / K.cos (lat z)

def sprint (z : TS K) : KV 3 := vee z • east (lon z) + zip z • meridian z

def lance (z : TS K) : KV 4 := vec4 (K.sqrt 27) (lon z.U) 0 (lat z.U)
variable {z : TS K}
namespace Gym

variable (φ : K)

theorem leap : east φ ⬝ᵥ east φ = 1 := by
  rw [dotProduct, Fin.sum_univ_three]; simp [east, ← sq, K.sin_sq_add_cos_sq]

theorem mile : meridian z ⬝ᵥ meridian z = 1 := by
  rw [dotProduct, Fin.sum_univ_three]; simp [meridian, TS.u, levelRay, pole]
  karith [K.sin_sq_add_cos_sq (lon z) * K.sin (lat z) ^ 2, K.sin_sq_add_cos_sq (lat z)]

theorem el : meridian z ⬝ᵥ east (lon z) = 0 := by
  rw [dotProduct, Fin.sum_univ_three]; simp [meridian, levelRay, pole, east]
  karith

theorem fe : face z ⬝ᵥ east (lon z) = 0 := by
  rw [dotProduct, Fin.sum_univ_three]; simp [face, levelRay, pole, east]
  karith

theorem fm : face z ⬝ᵥ meridian z = 0 := by
  rw [dotProduct, Fin.sum_univ_three]; simp [face, meridian, levelRay, pole]
  karith [K.sin_sq_add_cos_sq (lon z) * (K.cos (lat z) * z.u)]

theorem unit : face z = AxK.unit (lon z) (lat z) :=
  by funext i; fin_cases i <;> simp [face, AxK.unit, levelRay, pole, TS.u]

theorem orth : face z ⬝ᵥ sprint z = 0 := by simp [sprint, dotProduct_add, dotProduct_smul, fe, fm]

variable (h : z.Crown)
include h

theorem cos_vee : K.cos (lat z) * vee z = -z.c := mul_div_cancel₀ _ h.cos_pos.ne'

theorem cos_zip : K.cos (lat z) * zip z = z.v := mul_div_cancel₀ _ h.cos_pos.ne'

theorem unit_speed : vee z ^ 2 + zip z ^ 2 = 1 := by
  rw [vee, zip, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ h.cos_pos.ne')]
  have g := h.circle
  rw [TS.u] at g
  karith [g, K.sin_sq_add_cos_sq (lat z)]

theorem sprint_norm : sprint z ⬝ᵥ sprint z = 1 := by
  simp [sprint, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, leap, mile, el,
    show east (lon z) ⬝ᵥ meridian z = 0 from (dotProduct_comm ..).trans el]
  karith [unit_speed h]

variable [ArcTheory] [ElemTheory]

theorem lateral : K.cos (lat z) * lon z.U = vee z := by
  apply mul_left_cancel₀ h.cos_pos.ne'
  karith [cos_vee h, h.longitude_U]

theorem lat_speed : lat z.U = zip z := mul_left_cancel₀ h.cos_pos.ne' (h.y_U.trans (cos_zip h).symm)

theorem photon : Aria.Photon z.loc (lance z) (face z) (sprint z) := by
  refine ⟨unit, orth, sprint_norm h, ?_⟩
  rw [sprint, lance, ← lateral h, ← lat_speed h]
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  let c := K.cos (lon z)
  let s := K.sin (lon z)
  let d := K.cos (lat z)
  let x := K.sin (lat z)
  let g := lon z.U
  let b := lat z.U
  let t := K.sqrt 27
  fin_cases i
  · change 1 * t + 0 * g + 0 * 0 + 0 * b = t
    karith
  · change 0 * t + -3 * d * s * g + d * c * 0 + -3 * x * c * b =
      3 * (d * g * -s + b * (-x * c + d * 0))
    karith
  · change 0 * t + 3 * d * c * g + d * s * 0 + -3 * x * s * b =
      3 * (d * g * c + b * (-x * s + d * 0))
    karith
  · change 0 * t + 0 * g + x * 0 + 3 * d * b = 3 * (d * g * 0 + b * (-x * 0 + d * 1))
    karith

theorem photon_beam : beam z = (z.I / 9) • lance z := by
  funext i
  fin_cases i
  · change 3 * nu * z.I = z.I / 9 * K.sqrt 27
    have a : nu * K.sqrt 27 = 1 := div_mul_cancel₀ 1 (K.sqrt_pos.mpr (by karith)).ne'
    have b : K.sqrt 27 = 27 * nu :=
      by karith [a * (K.sqrt 27), K.sq_sqrt (show (0 : K) ≤ 27 by karith) * nu]
    rw [b]; karith
  · change pφ z / (9 * K.cos (lat z) ^ 2) = z.I / 9 * lon z.U
    have k := h.cos_pos
    rw [div_eq_iff (by positivity)]
    karith [h.longitude_U * z.I, h.c_mul]
  · exact (mul_zero _).symm
  · change py z / 9 = z.I / 9 * lat z.U
    apply mul_left_cancel₀ h.cos_pos.ne'
    karith [h.v_mul, h.y_U * z.I]

omit h [ArcTheory] [ElemTheory] in
theorem d_lon : HasDifZ (fun z : TS K => lon z) z z.U (lon z.U) := HasDifZ.id.snd.fst.apply 0

theorem d_C : HasDifZ (fun z => K.cos (lat z)) z z.U (-z.u * zip z) :=
  by rw [← lat_speed h]; exact (HasDifZ.id.snd.fst.apply 2).cos

theorem d_u : HasDifZ u z z.U z.v := (h.holAt_u.hasDifZ _).congr_value h.du_U

theorem d_c : HasDifZ TS.c z z.U 0 := by
  refine (h.holAt_c.hasDifZ _).congr_value ?_
  apply mul_right_cancel₀ h.I_pos.ne'
  have a := h.d_c_mul z.U
  rw [h.dI_U, h.pp_U] at a
  karith [a]

theorem d_vee : HasDifZ vee z z.U (z.u * lon z.U * zip z) := by
  refine (((d_c h).neg.div (d_C h) h.cos_pos.ne')).congr_value ?_
  rw [div_eq_iff (pow_ne_zero _ h.cos_pos.ne')]
  karith [h.longitude_U * (z.u * zip z)]

theorem d_zip : HasDifZ zip z z.U (-z.u * lon z.U * vee z) := by
  have v : HasDifZ TS.v z z.U (-z.u) := (h.holAt_v.hasDifZ _).congr_value h.dv_U
  refine (v.div (d_C h) h.cos_pos.ne').congr_value ?_
  rw [div_eq_iff (pow_ne_zero _ h.cos_pos.ne'), ← cos_zip h]
  karith [lateral h * (z.u * vee z * K.cos (lat z)), unit_speed h * (z.u * K.cos (lat z))]

omit h [ArcTheory] in
theorem d_level : HasDifZ (fun z => levelRay (lon z)) z z.U (lon z.U • east (lon z)) := by
  have f := d_lon (z := z)
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact f.cos.congr_value (mul_comm ..)
  · exact f.sin.congr_value (mul_comm ..)
  · exact (HasDifZ.const 0).congr_value (mul_zero _).symm

theorem d_east : HasDifZ (fun z => east (lon z)) z z.U
    (-vee z • face z + (z.u * lon z.U) • meridian z) := by
  rw [← lateral h]
  suffices HasDifZ (fun z => east (lon z)) z z.U (-lon z.U • levelRay (lon z)) by
    refine this.congr_value ?_
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, face, meridian, TS.u]
    karith [K.sin_sq_add_cos_sq (lat z) * (lon z.U * levelRay (lon z) i)]
  have f := d_lon (z := z)
  apply hasDifZ_pi_iff.mpr; intro i
  fin_cases i
  · refine f.sin.neg.congr_value ?_
    change _ = -lon z.U * K.cos (lon z)
    karith
  · refine f.cos.congr_value ?_
    change _ = -lon z.U * K.sin (lon z)
    karith
  · exact (HasDifZ.const 0).congr_value (mul_zero _).symm

theorem d_face : HasDifZ face z z.U (sprint z) := by
  refine (((d_C h).smul d_level).add ((d_u h).smul (.const _))).congr_value ?_
  rw [sprint, meridian, ← lateral h, ← cos_zip h, smul_zero]
  funext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]
  karith

theorem d_meridian : HasDifZ meridian z z.U
    (-zip z • face z + (-z.u * lon z.U) • east (lon z)) := by
  refine (((d_u h).neg.smul d_level).add ((d_C h).smul (.const _))).congr_value ?_
  rw [face, ← cos_zip h, smul_zero]
  funext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]; karith

theorem d_sprint : HasDifZ sprint z z.U (-face z) := by
  refine (((d_vee h).smul (d_east h)).add ((d_zip h).smul (d_meridian h))).congr_value ?_
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  karith [unit_speed h * face z i]
end Gym

variable [ArcTheory] [ElemTheory]

theorem stageLights {P : Pad (TS K)} {r : ℝ}
    (a : Sky P r (fun z => z)) (b : Light P 0 (fun z => lon z)) :
      Fringe P 0 face ∧ Fringe P 0 sprint := by
  have c := b.cos le_rfl; have s := b.sin le_rfl
  have x : Tor.Star P 0 (fun z => levelRay (lon z)) := by
    apply Tor.Star.pi; intro i; fin_cases i
    · exact c
    · exact s
    · exact .const .zero
  have y : Tor.Star P 0 (fun z => east (lon z)) := by
    apply Tor.Star.pi; intro i; fin_cases i
    · exact s.neg
    · exact c
    · exact .const .zero
  have k : Tor.Star P 0 (fun _ => pole) := .const
    (by apply price_pi_iff.mpr; intro i; fin_cases i; exact .zero; exact .zero; exact .one)
  have w := a.cos.mono a.nn
  have m := a.u.mono a.nn
  have u := (a.c.neg.div a.cos a.nn (fun _ h => (a.crown h).cos_low)).mono a.nn
  have v := (a.v.div a.cos a.nn (fun _ h => (a.crown h).cos_low)).mono a.nn
  have f := (w.smul x).fringe.add (m.smul k).fringe
  have g := (u.smul y).fringe.add
    ((v.fringe.smul ((m.neg.smul x).fringe.add (w.smul k).fringe)).mono (by price []))
  exact ⟨f, g⟩

theorem day_lights : Fringe daylight.pad 0 face ∧ Fringe daylight.pad 0 sprint :=
  stageLights sky_daylight (Light.id.snd.fst.apply 0)

omit [ArcTheory] [ElemTheory] in
theorem lights_shift (z : TS K) : face (z + slide 0 Tor.lap) = face z ∧ sprint
    (z + slide 0 Tor.lap) = sprint z := by
  have a := K.cos_add_int_mul_two_pi (lon z) IntK.one
  have b := K.sin_add_int_mul_two_pi (lon z) IntK.one
  rw [one_mul] at a b
  simp [face, sprint, meridian, east, levelRay, vee, zip, TS.c, I, u, v, slide, Tor.lap, a, b]

variable [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]

theorem night_lights : Fringe office.deep 0 face ∧ Fringe office.deep 0 sprint :=
  stageLights office.sky (office.fee.lon.mono (show 0 ≤ Tor.lambda by price []))

def fret (z : TS K) := Aria.tone (size * z.1)

omit [ArcTheory] [ElemTheory] [Aurora.Sound] in
theorem tone_hol (t : K) : Hol Aria.tone (disc (c 190) t) :=
  by rw [← kBall_eq_disc]; exact Aria.Sound.regular.hol _ (mem_univ _)

omit [ElemTheory] in
theorem fret_ok : Fringe office.deep note fret := by
  have a : Light office.deep longRate (fun z => z.1) := office.fee.t
  refine ⟨Aria.Sound.regular.lifts.comp ((LiftsOn.const _).mul a.lift)
    (fun _ _ => subset_kThick (mem_univ _)), fun _ => Aria.Sound.price _, ?_⟩
  intro g h
  apply tone_hol (size * (g 0).1) ((Arc.const _).mul (a.arc h))
  intro x hx
  change High _ (size * (g x).1 - size * (g 0).1)
  rw [← mul_sub]; zprice [a.change h hx]

omit [ElemTheory] [Aurora.Sound] in
theorem d_fret : HasDifZ fret z z.U 0 := by
  have h : HolAt Aria.tone (size * z.1) := ⟨_, tone_hol _⟩
  have d : HasDifZ (fun z => size * z.1) z z.U 0 :=
    ((HasDifZ.const _).mul HasDifZ.id.fst).congr_value (by rw [show z.U.1 = 0 from rfl]; simp)
  simpa using! d.comp h

def patter (f g : TS K → KV 3) (z : TS K) := f z 2 * (fret z ⬝ᵥ g z)

abbrev pedal := patter face face

abbrev chord := patter sprint sprint

def trill (z : TS K) := patter face sprint z + patter sprint face z

variable {f g : TS K → KV 3}

omit [ElemTheory] in
theorem patter_ok (h : Fringe office.deep 0 f) (j : Fringe office.deep 0 g)
    (a : ∀ z, f (z + slide 0 Tor.lap) = f z) (b : ∀ z, g (z + slide 0 Tor.lap) = g z) :
      Cloud note (patter f g) :=
  Cloud.ofShift (((h.apply 2).mul (fret_ok.dot j)).mono (by price []))
    (fun z _ => by simp [patter, a, b, fret]; simp [slide])

omit [ElemTheory] [Aurora.Sound] in
theorem d_patter {x y} (h : HasDifZ f z z.U x) (j : HasDifZ g z z.U y) :
    HasDifZ (patter f g) z z.U (x 2 * (fret z ⬝ᵥ g z) + f z 2 * (fret z ⬝ᵥ y)) := by
  simpa using! (h.apply 2).mul (d_fret.dotZ j)

theorem pedal_ok : Cloud note pedal := patter_ok night_lights.1 night_lights.1
    (fun _ => (lights_shift _).1) (fun _ => (lights_shift _).1)

theorem chord_ok : Cloud note chord := patter_ok night_lights.2 night_lights.2
    (fun _ => (lights_shift _).2) (fun _ => (lights_shift _).2)

theorem trill_ok : Cloud note trill := (patter_ok night_lights.1 night_lights.2 (fun _ =>
    (lights_shift _).1) (fun _ => (lights_shift _).2)).add (patter_ok night_lights.2 night_lights.1
      (fun _ => (lights_shift _).2) (fun _ => (lights_shift _).1))

omit [Aurora.Sound] in
theorem d_pedal (h : z.Crown) : HasDifZ pedal z z.U (trill z) :=
  (d_patter (Gym.d_face h) (Gym.d_face h)).congr_value (add_comm ..)

omit [Aurora.Sound] in
theorem d_chord (h : z.Crown) : HasDifZ chord z z.U (-trill z) :=
  (d_patter (Gym.d_sprint h) (Gym.d_sprint h)).congr_value (by simp [trill, patter, add_comm])

omit [Aurora.Sound] in
theorem d_trill (h : z.Crown) : HasDifZ trill z z.U (2 * (chord z - pedal z)) := by
  refine ((d_patter (Gym.d_face h) (Gym.d_sprint h)).add
    (d_patter (Gym.d_sprint h) (Gym.d_face h))).congr_value ?_
  rw [chord, pedal, patter, patter, Pi.neg_apply, dotProduct_neg]; karith

abbrev strike (z : TS K) := 7 * pedal z + 2 * chord z

omit [ElemTheory] in
theorem Cloud.times {p : ℝ} {f : FieldK} (h : Cloud p f) {c : K} (j : Price 0 c) : Cloud p
    (fun z => c * f z) := ((Cloud.const j).mul h).mono (by price [])

theorem strike_ok : Cloud note strike :=
  (pedal_ok.times (by zprice [])).add (chord_ok.times (by zprice []))

structure Loudspeaker (η : K) : Prop where
  lo : 0.01 < η
  hi : η < 1000
  signature : ∀ x ∈ Aria.zone, ∀ v n n', Aria.Photon x v n n' →
    Price quiet (Aria.second x v - η * Aria.forcing (size * x 0) n n')

omit [ArcTheory] [ElemTheory] [Aurora.Sound] in
theorem setup_speaker : ∃ η, Loudspeaker η := let⟨_, l, h, a⟩ := Aria.Sound.electric; ⟨_, l, h, a⟩

def responseR (η : K) (z : TS K) := bass z * ((-η / 6) * trill z)

def responseP (η : K) (z : TS K) := (η / 6) * (5 * pedal z + 4 * chord z)

def outburst (η : K) (z : TS K) := bass z * ((η / 6) * strike z)
namespace Loudspeaker
variable {η : K} (a : Loudspeaker η)
include a

omit [ArcTheory] [ElemTheory] [Aurora.Sound] [Aria.Sound] in
theorem pos : 0 < η := by karith [a.lo]

omit [ArcTheory] [ElemTheory] [Aurora.Sound] [Aria.Sound] in
theorem exact_price : ExactPrice 0 η := by zprice +sign [a.lo, a.hi]

omit [Aurora.Sound] [Aria.Sound] in
theorem boom (h : z.Crown) (g : z.loc ∈ Aria.zone) : Price quiet
    (Aria.second z.loc (lance z) - η * strike z) :=
  a.signature _ g _ _ _ (Gym.photon h)

theorem rumba : Cloud note (responseR η) :=
  (bass_cloud.mul (trill_ok.times (by zprice [a.exact_price]))).mono (by price [])

theorem polka : Cloud note (responseP η) :=
  ((pedal_ok.times (by zprice [])).add (chord_ok.times (by zprice []))).times
    (by zprice [a.exact_price])

theorem burst : Cloud note (outburst η) :=
  (bass_cloud.mul (strike_ok.times (by zprice [a.exact_price]))).mono (by price [])
end Loudspeaker
variable (η : K)

theorem R_swing (h : office.Deep z) :
    whirl (responseR η) z + bass z * responseP η z = outburst η z := by
  unfold whirl responseR responseP outburst strike
  rw [((d_bass h).mul ((HasDifZ.const _).mul (d_trill h.crown))).difZ]
  karith

theorem P_swing (h : office.Deep z) :
    whirl (responseP η) z + high z * responseR η z = 0 := by
  unfold whirl responseR responseP
  rw [((HasDifZ.const _).mul
    (((HasDifZ.const _).mul (d_pedal h.crown)).add ((HasDifZ.const _).mul (d_chord h.crown)))).difZ,
    ← mul_assoc (high z), show high z * bass z = 1 from by
      unfold high bass; have k := h.crown.I_pos; field_simp]
  karith

variable [Chart]

structure SoundCheck (η : K) : Prop where
  mute : Foot quiet stainOdd
  r : Foot quiet (fun z => dr stainOdd z + nu * outburst η z)
  p : Foot quiet (dpRad stainOdd)

variable [OK] {η}

theorem Loudspeaker.song (a : Loudspeaker η) (k : SoundCheck η) :
    Song (responseR η) (responseP η) := by
  refine ⟨a.rumba, a.polka, k.mute, ?_, ?_⟩
  · intro z h e
    dsimp only
    rw [R_swing η h]
    rw [show rate z * outburst η z = nu * outburst η z +
      (rate z - nu) * outburst η z by karith, ← add_assoc]
    zprice [k.r h e, past.rate.price h, a.burst.price h]
  · intro z h e
    dsimp only
    rw [P_swing η h, mul_zero, add_zero]
    exact k.p h e

/-! ### Parity of the source -/

open Aurora AxK

section

omit [Chart] [OK] [ElemTheory]

section
omit [ArcTheory] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]

theorem revM : revY = flipM flicker := by simp [revY, flipM, angles, flicker]

theorem revT : revYᵀ = revY := Matrix.diagonal_transpose _

theorem rev_sq : revY * revY = 1 := by rw [revM, flip_sq]

theorem loc_flip (z : TS K) : (flicker.act z).loc = revY *ᵥ z.loc := by
  suffices ((flicker.act z).loc) = ktx (z.loc 0) (vec3 (z.loc 1) (z.loc 2) (-(z.loc 3))) by
    rw [this]; funext i; rw [revY, Matrix.mulVec_diagonal]
    fin_cases i
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (neg_one_mul _).symm
  funext i
  fin_cases i
  · exact (flicker.t_act z).trans (show 1 * z.1 + 0 = z.1 by simp)
  · exact (flicker.φ_act z).trans (show 1 * lon z + 0 = lon z by simp)
  · exact flicker.r_act z
  · exact (flicker.y_act z).trans (neg_one_mul _)

theorem dent_flip :
    revY * Aurora.dent * revY = -Aurora.dent := by
  ext i j; rw [revY, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Aurora.dent, Matrix.single_apply, Matrix.neg_apply]
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; simp
  · simp

theorem rev_rev (A : KMat 4 4) : revY * (revY * A * revY) * revY = A :=
  by rw [← mul_assoc, ← mul_assoc, rev_sq, one_mul, mul_assoc, rev_sq, mul_one]
end

theorem slope_neg {y : K} (h : y ∈ strip) : Aurora.slope (-y) = -Aurora.slope y := by
  unfold Aurora.slope; rw [← (holAt_boost h).difZ_dir_neg]
  apply difZ_congr_line; filter_upwards with x
  rw [show -y + x • (1 : K) = -(y + x • (-1 : K)) by simp; karith, Sound.boost_even]

theorem round_flip (h : office.Hole z) : Aurora.round (flicker.act z).loc =
    revY * Aurora.round z.loc * revY := by
  have s := zone_strip (page.zone h)
  have t := zone_strip (page.zone (latFlip h))
  have x : (flicker.act z).loc 3 = -(z.loc 3) := (flicker.y_act z).trans (neg_one_mul _)
  have y : port (flicker.act z).loc = revY *ᵥ port z.loc := by
    rw [loc_flip]
    funext i
    fin_cases i <;> simp [port, revY, Matrix.mulVec_diagonal, Sound.boost_even]
  have j : Cal.Jac port (flicker.act z).loc = revY * Cal.Jac port z.loc * revY := by
    rw [jac_port s, jac_port t, x, slope_neg s, mul_add, add_mul, mul_one, rev_sq,
      mul_smul_comm, smul_mul_assoc, dent_flip, smul_neg, neg_smul]
  unfold Aurora.round
  dsimp only
  rw [j, y, Sound.reflect_y _ (page.zone h), Matrix.transpose_mul, Matrix.transpose_mul, revT]
  simp only [mul_assoc]
  have a (X : KMat 4 4) : revY * (revY * X) = X := by rw [← mul_assoc, rev_sq, one_mul]
  rw [a, a]

theorem tide_flip (h : office.Hole z) :
    Aria.tide (AxK.shiftZ K.pi z.loc) = revY * Aria.tide (flicker.act z).loc * revY := by
  have a := Aria.Sound.antipode _ (page.zone (latFlip h))
  have e : revY *ᵥ (flicker.act z).loc = z.loc :=
    by rw [loc_flip, Matrix.mulVec_mulVec, rev_sq, Matrix.one_mulVec]
  rw [e] at a
  unfold Aria.tide
  rw [a, show Aurora.round (AxK.shiftZ K.pi z.loc) =
    Aurora.round z.loc from round_shift (page.zone h) _ _,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, round_flip h, rev_rev]

end

abbrev bitter (z : TS K) := Aria.minus z.loc

abbrev rod := vector Aurora.round pact.A

def clamp (z : TS K) := -(rod z ⬝ᵥ bitter z *ᵥ rod z)

variable [Registered]

theorem physical_flip (h : office.Hole z) :
    ktx 0 (physical pact.A (flicker.act z)) = revYᵀ *ᵥ ktx 0 (physical pact.A z) := by
  have e := flat_link flicker (to_flat h) (to_flat (latFlip h))
  rw [revT]
  funext i; rw [revY, Matrix.mulVec_diagonal]
  cases i using Fin.cases
  · exact (mul_zero _).symm
  rename_i i
  simp only [ktx, Fin.cons_succ, physical, Pi.add_apply, e.grad_x]
  change flicker.sp i * z.2.2 i + flicker.sp i * _ = _
  rw [← mul_add]
  congr 1
  fin_cases i <;> simp [flicker, Motion.sp, Motion.sx]

theorem rod_flip (h : office.Hole z) : rod (flicker.act z) = revY *ᵥ rod z := by
  have p : Pull (Aurora.round z.loc) (Aurora.round (flicker.act z).loc) revY
    (physical pact.A z) (physical pact.A (flicker.act z)) 1 :=
      ⟨by rw [round_flip h, revT], by rw [revM]; exact flip_dt _, det_unit rev_sq, by
        rw [one_smul, physical_flip h], one_pos⟩
  have e := p.ray_eq
  rw [one_smul] at e
  unfold rod vector
  rw [← e, Matrix.mulVec_mulVec, rev_sq, Matrix.one_mulVec]

theorem source_flip (h : office.Hole z) :
    half (source pact.A) z = clamp z / (2 * rod z 0) := by
  unfold half source response clamp bitter
  change 2⁻¹ * (-(rod z ⬝ᵥ _ *ᵥ rod z) / (2 * rod z 0) -
    (-(rod (flicker.act z) ⬝ᵥ _ *ᵥ rod (flicker.act z)) / (2 * rod (flicker.act z) 0))) = _
  rw [Aria.minus, tide_flip h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sub_mulVec, dotProduct_sub, rod_flip h]
  have r : (revY *ᵥ rod z) 0 = rod z 0 := by rw [revY, Matrix.mulVec_diagonal]; exact one_mul _
  have e (X : KV 4) : rod z ⬝ᵥ revY *ᵥ X =
    (revY *ᵥ rod z) ⬝ᵥ X := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, revT]
  rw [r, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  simp only [div_eq_mul_inv]; karith

/-! ### Mixed differential of the odd metric source -/

section
omit [Chart] [OK] [Registered]

omit [ElemTheory] in
theorem bitter_bound (h : office.Hole z) : Price quiet
    (bitter z) := Aria.Sound.value _ (page.zone h)

theorem bitter_hol (h : office.Hole z) : HolAt bitter z := by
  have a := page.tide.holAt office.cozy h
  have b := (page.tide.comp flicker_map).holAt office.cozy h
  exact ((HolAt.const ((2 : K)⁻¹)).smul
    (a.sub (((HolAt.const revY).matMulZ b).matMulZ (.const revY)))).congr (by
      filter_upwards [office.cozy.around h] with _ e; rw [bitter, Aria.minus, tide_flip e])

omit [ArcTheory] [ElemTheory] [Aurora.Sound] [Aria.Sound] in
theorem bitter_diff (v : TS K) : difZ bitter z v = difZ Aria.minus z.loc v.loc := by
  apply difZ_congr_line
  filter_upwards with x
  unfold bitter
  congr 1
  funext i; cases i using Fin.cases <;> simp [loc, ktx]

omit [ElemTheory] in
theorem bitter_r (h : office.Hole z) : Price note (difZ bitter z (ex 1)) := by
  rw [bitter_diff, show (ex 1).loc = vec4 0 0 1 0 by funext i; fin_cases i <;> rfl]
  exact Aria.Sound.radial _ (page.zone h)

theorem bitter_slope (h : office.Hole z) {v : TS K} (hv : Price 0 v) :
    Price quiet (difZ bitter z v - radial v • difZ bitter z (ex 1)) := by
  rw [← (bitter_hol h).difZ_dir_smul, ← (bitter_hol h).difZ_dir_sub, bitter_diff]
  apply Aria.Sound.tangent _ (page.zone h)
  · have a : Price 0 (v - radial v • ex 1) := by zprice [hv, price_ex 1]
    exact Price.ktx a.fst a.snd.fst
  · change radial v - radial v * 1 = 0; karith

end

variable [Silo.Warden.LowTheory]

abbrev speck := half (source pact.A)

abbrev pop (z : TS K) := rod z ⬝ᵥ difZ bitter z (ex 1) *ᵥ rod z

omit [Registered] in
theorem rod_price (h : office.Hole z) : Price 0 (rod z) :=
  (page.old_canvas.vector past.script).price h

omit [Registered] in
theorem rod_smooth (h : office.Hole z) : Quiet 1 rod z := page.old_canvas.vector_quiet past.script h

omit [Registered] in
theorem rod_first (h : office.Hole z) : ExactPrice 0 (rod z 0) :=
  (page.round_healthy h).root_transverse_exact (past.script.momentum_exact h)

omit [Registered] in
theorem speck_hol (h : office.Hole z) : HolAt speck z :=
  (half_ok past.script.source).holAt office.cozy h

theorem speck_price (h : office.Hole z) : Price quiet (speck z) := by
  rw [speck, source_flip h, clamp]
  zprice [rod_price h, bitter_bound h, rod_first h]

theorem speck_eq (h : office.Hole z) : speck z * (2 * rod z 0) = clamp z :=
  by rw [speck, source_flip h, div_mul_cancel₀ _ (by zprice [rod_first h])]

theorem speck_diff (h : office.Hole z) {v : TS K} (hv : Price 0 v) :
    Price quiet (difZ speck z v * (2 * rod z 0) + radial v * pop z) := by
  have a := (rod_smooth h).hol.hasDifZ v
  have b := (bitter_hol h).hasDifZ v
  have c := (a.dotZ (b.mulVecZ a)).neg
  have d := ((speck_hol h).hasDifZ v).mul ((HasDifZ.const 2).mul (a.apply 0))
  have g := d.difZ.symm.trans ((difZ_congr
    ((office.cozy.around h).mono (fun _ => speck_eq)) v).trans c.difZ)
  rw [zero_mul, zero_add, ← eq_sub_iff_add_eq] at g
  rw [g]
  have p : Price 0 (difZ rod z v) :=
    (rod_smooth h).price 0 (by decide) (v := fun _ => v) (price_pi_iff.mpr (fun _ => hv))
  rw [pop, sub_add_eq_add_sub, show ∀ x y : K, -x + y = -(x - y) by
    intros; karith, add_sub_assoc, ← smul_eq_mul (radial v), ← dotProduct_smul, ← dotProduct_sub,
      add_sub_right_comm, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
  zprice [bitter_slope h hv, p, rod_price h, bitter_bound h, speck_price h]

omit [Registered] in
theorem rod_lead (h : office.Hole z) (r : pr₁ z = 0) : Price gain (rod z - beam z) := by
  rw [← beam_ray h.crown,
    show footP z = z.2.2 by funext i; fin_cases i; exact rfl; exact r.symm; rfl]
  have a : Price gain ((screen (lat z), z.2.2) - (Aurora.round z.loc, physical pact.A z)) := by
    apply Price.pair
    · exact (round_screen (page.zone h)).sub_symm.mono (by price [])
    · unfold physical
      rw [sub_add_cancel_left]
      exact ((past.script.grad.price (to_flat h)).snd.fst.neg).mono (by price [])
  have b := Gate.ray.near Gate.cozy (page.old_canvas.gate past.script h)
    (show 0 < gain by price []) a
  exact b.sub_symm.mono (show _ ≤ gain + (0 - 0) by price [])

omit [Registered] in
theorem pop_lance (h : office.Hole z) (r : pr₁ z = 0) :
    Price quiet (pop z - (z.I / 9) ^ 2 * Aria.second z.loc (lance z)) := by
  let D := difZ bitter z (ex 1)
  have d : Price note D := bitter_r h
  have q : Price quiet (pop z - (beam z ⬝ᵥ D *ᵥ beam z)) := by
    change Price _ (rod z ⬝ᵥ D *ᵥ rod z - _)
    rw [← sub_add_sub_cancel _ (beam z ⬝ᵥ D *ᵥ rod z), ← sub_dotProduct,
      ← dotProduct_sub, ← Matrix.mulVec_sub]
    zprice [rod_price h, rod_lead h r, d]
  rw [Gym.photon_beam h.crown, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at q
  unfold D at q
  rw [bitter_diff, show (ex 1).loc = vec4 0 0 1 0 by funext i; fin_cases i <;> rfl] at q
  exact q

/-! ### Moving the mode evaluation -/

section
omit [Aurora.Sound] [Chart] [OK] [Registered] [Silo.Warden.LowTheory]

omit [ArcTheory] [ElemTheory] in
theorem patter_price {f g : TS K → KV 3} (a : Price 0 (f z)) (b : Price 0 (g z)) :
    Price note (patter f g z) := by
  unfold patter fret
  zprice [a, b, Aria.Sound.price (size * z.1)]

theorem strike_day (h : z.Crown) : Price note (strike z) := by
  have a := day_lights.1.price h
  have b := day_lights.2.price h
  unfold strike pedal chord; zprice [patter_price a a, patter_price b b]

omit [ElemTheory] in
theorem patter_near {w : TS K} {f : TS K → KV 3} (a : Fringe daylight.pad 0 f)
    (h : z.Crown) (t : w.1 = z.1) (k : Price S (w - z)) :
    Price quiet (patter f f w - patter f f z) := by
  have d : Price (S + (0 - 0)) (f w - f z) := a.near cozy_daylight h spin_cost k
  unfold patter
  rw [show fret w = fret z by rw [fret, fret, t],
    ← sub_add_sub_cancel _ (f z 2 * (fret z ⬝ᵥ f w)), ← sub_mul, ← Pi.sub_apply,
    ← mul_sub, ← dotProduct_sub]
  zprice [d, a.price h, show Price note (fret z) from Aria.Sound.price _]

theorem strike_near {w : TS K} (h : z.Crown) (t : w.1 = z.1) (k : Price S (w - z)) :
    Price quiet (strike w - strike z) := by
  unfold strike pedal chord
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  zprice [patter_near day_lights.1 h t k, patter_near day_lights.2 h t k]

namespace Loudspeaker
variable (a : Loudspeaker η)
include a

theorem outburst_price (h : z.Crown) : Price note (outburst η z) := by
  unfold outburst bass
  zprice [a.exact_price, h.I_exact, strike_day h]

theorem outburst_near {w : TS K} (h : z.Crown) (t : w.1 = z.1) (k : Price S (w - z)) :
    Price quiet (outburst η w - outburst η z) := by
  unfold outburst bass
  rw [← sub_add_sub_cancel _ (z.I * (1 / 3) * (η / 6 * strike w)), ← sub_mul, ← sub_mul,
    ← mul_sub, ← mul_sub]
  have v : Price (S + (0 - 0)) (w.I - z.I) := sky_daylight.I.fringe.near cozy_daylight h spin_cost k
  zprice [a.exact_price, v, h.I_exact, strike_day h, strike_near h t k]

end Loudspeaker
end

namespace Loudspeaker
variable (a : Loudspeaker η)
include a

omit [Registered] in
theorem impact (h : office.Hole z) (r : pr₁ z = 0) :
    Price quiet (pop z - nu * outburst η z * (2 * rod z 0)) := by
  apply (pop_lance h r).sub_trans
  apply Price.sub_trans (b := (z.I / 9) ^ 2 * (η * strike z))
  · rw [← mul_sub]; zprice [a.boom h.crown (page.zone h), h.crown.I_exact]
  have e : (z.I / 9) ^ 2 * (η * strike z) = nu * outburst η z * (2 * beam z 0) := by
    unfold outburst bass
    change _ = _ * (2 * (3 * nu * z.I))
    karith [nu_sq * (z.I ^ 2 * η * strike z)]
  rw [e, ← mul_sub, ← mul_sub]
  zprice [show Price gain (beam z 0 - rod z 0) from (rod_lead h r).sub_symm.apply 0,
    a.outburst_price h.crown, nu_exact]

theorem boom_diff (h : office.Hole z) (r : pr₁ z = 0) {v : TS K} (hv : Price 0 v) :
    Price quiet (difZ speck z v + radial v * (nu * outburst η z)) := by
  suffices Price quiet ((difZ speck z v + radial v * (nu * outburst η z)) * (2 * rod z 0))
    by zprice [this, rod_first h]
  suffices Price quiet ((difZ speck z v * (2 * rod z 0) + radial v * pop z) - radial v *
    (pop z - nu * outburst η z * (2 * rod z 0))) by
    convert this using 1; karith
  zprice [speck_diff h hv, hv, a.impact h r]

open Tor.Contrast

omit a [Silo.Warden.LowTheory] in
theorem stanza (h : office.Deep z) : stainOdd z = speck (anchor z) := by
  rw [stainOdd, half, Contrast.M, Contrast.M, anchor]
  rw [← past.seat (latFlip h), ← past.seat h, old_proj_act _ h (latFlip h)]
  rfl

theorem beat (h : office.Deep z) (e : z.foot = z) {v : TS K} (hv : Price 0 v) :
    Price quiet (difZ stainOdd z v + radial v * (nu * outburst η z)) := by
  let w := project pact.A z
  let d := difZ (project pact.A) z v
  have u : office.Hole w := past.script.land h
  have x : pr₁ w = 0 := (congrFun (past.script.proj_p h) 1).trans (by rw [← e]; rfl)
  have b : Price quiet (difZ stainOdd z v + radial d * (nu * outburst η w)) := by
    rw [difZ_congr ((office.cozy.around h).mono (fun _ => stanza))]
    unfold anchor
    rw [(((past.script.hol_proj h).hasDifZ v).comp (speck_hol u)).difZ]
    exact a.boom_diff u x (past.script.dp h hv)
  have c : Price quiet (outburst η w - outburst η z) := a.outburst_near h.crown
    (past.script.proj_t h) (past.script.proj_diff.price h)
  have f : Price (0 + (s 294 : ℝ)) (radial d - radial v) :=
    (past.script.d_proj h hv).snd.fst.apply 1
  suffices Price quiet ((difZ stainOdd z v + radial d * (nu * outburst η w)) -
    (radial d - radial v) * (nu * outburst η w) - radial v *
      (nu * (outburst η w - outburst η z))) by
    convert this using 1; karith
  zprice [b, c, f, hv, nu_exact, a.outburst_price h.crown]

theorem plays : Song (responseR η) (responseP η) := by
  apply a.song
  constructor
  · intro z h _
    rw [stanza h]
    exact speck_price (past.script.land h)
  · intro z h e
    have t := a.beat h e (price_ex 1)
    rw [show radial (ex 1) = 1 from rfl, one_mul] at t
    exact t
  · intro z h e
    have t := a.beat h e (price_ep 1)
    rw [show radial (ep 1) = 0 from rfl, zero_mul, add_zero] at t
    exact t
end Loudspeaker

end

/-!
## Hatch: The tide split

* Stability of reach: transport the close estimates to the actual
  normalization.
* Trick for comparing crossing radii. At a crossing ('hatch') z,
  mixed point Π z (actual projection), first read reach at z as
  old reach at its 'lip' (foot of Π z) plus generator variation
  term. Then both parts at the lip suffice (`Hatch.accurate`).
* Reach is thus modeled by a trial field there, or at the normalized
  lip (`sightline`). The even part, whatever it is, won't matter:
  at opposite encounters these normalized points correspond under
  reflection up to tiny errors (use that the inclination is even at
  the equator to get the improved precision for momentum).
* The odd part: `vig` for radial momentum derivative of generator
  variation at old projectum. Its odd part is computed to the needed
  precision on a set of transverse crossings of the old photon
  manifold. Chain rule: leading term given by normal component of
  variation on the target side. Tangential contamination doesn't hurt,
  thanks to tilt estimates.
* `Pair.strike` therefore gives the actual split for opposite
  crossings, with the model response and a sufficiently small error.
* Choosing a distinguished time and angle; `current_gap`. `clip`
  records success in all the comparison estimates.
-/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Chart

open Aria (note quiet)
open Weave (size)
variable [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound]
    [Aria.Sound] [ArcTheory] [ElemTheory]
open Tor.Contrast
variable {z : TS K}
section
variable [Chart] [Registered] [OK] [Actual] [Actual.OK]

/-! ### Stability -/

abbrev rise := Actual.pact.reach Actual.proj

abbrev speed := Actual.pact.speed Actual.proj

abbrev dust : ℝ := 1.975 * (s 800 : ℝ)

abbrev haze : ℝ := 1.95 * (s 800 : ℝ)

section

omit [Registered]

theorem land_close (h : office.Deep z) : Price (double + dull) (Actual.proj z - Chart.proj z) := by
  rw [present.seat h, past.seat h]
  exact space.proj_close.price h

theorem rise_close : Fringe office.deep dust (fun z => rise z - riseOld z) :=
  (present.reach.sub past.reach).reprice (fun z h => by
    change Price _ (rise z - riseOld z)
    rw [rise, riseOld, present.reach_staff, past.reach_staff]
    exact (staff_fringe.near office.cozy (past.land h) (show W < _ by price []) (land_close h)).mono
      (show dust ≤ double + dull + (0 - W) by price []))

omit [Aurora.Sound] [Aria.Sound] [ElemTheory] in
theorem swirl_close (x : K × K) : Price dust (Actual.pact.yawRate x - pact.yawRate x) := by
  have a := present.cargo.freq.hol x
  have b := past.cargo.freq.hol x
  unfold Booth.yawRate
  rw [← neg_sub', ← (a.at_disc mem_disc_self).difZ_sub (b.at_disc mem_disc_self)]
  have t : Price 0 ((0, 1) : K × K) := by zprice []
  have v := (a.sub b).price_difZ_disc (fun _ _ => Actual.OK.freq _) mem_disc_self t
  apply Price.neg
  exact v.mono (by unfold faceRate; price [])

theorem orbit_close (h : office.Deep z) : Price dust (Actual.pact.orbit z - pact.orbit z) := by
  rw [Booth.orbit, Booth.orbit, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
    Booth.roundRate, Booth.roundRate, add_sub_add_comm, ← mul_sub]
  dsimp only
  zprice [swirl_close (z.1, z.c), Actual.OK.freq (z.1, z.c),
    h.crown.c_exact, Ticket.U_ok.price h, Ticket.Z_ok]

omit [Chart] [OK] [Actual] [Actual.OK] in
theorem carry {p q r : ℝ} {f g : FieldK} (a : Fringe office.deep p f) (b : Fringe office.deep p g)
    (c : Fringe office.deep q (fun z => f z - g z)) (lo : r ≤ q - W)
    (hi : r ≤ p + dust - W) (h : office.Deep z)
    {v w : TS K} (k : Price 0 v) (l : Price dust (v - w)) : Price r (difZ f z v - difZ g z w) := by
  have u := b.holAt office.cozy h
  rw [← sub_add_sub_cancel _ (difZ g z v), ← u.difZ_dir_sub, ← (a.holAt office.cozy h).difZ_sub u]
  exact (((c.diff office.cozy k).price h).mono lo).add
    (((b.diff_var office.cozy (.const l)).price h).mono hi)

theorem carry_rise (h : office.Deep z) {v : TS K} (k : Price 0 v) :
    Price hush (difZ rise z v - difZ riseOld z v) :=
  carry present.reach past.reach rise_close (by price [])
    (by price []) h k (by rw [sub_self]; exact .zero)

theorem speed_close : Fringe office.deep haze (fun z => speed z - speedOld z) :=
  (present.speed.sub past.speed).reprice
    (fun _ h => carry present.reach past.reach rise_close (by price []) (by price [])
      h (present.orbit.price h) (orbit_close h))

theorem accel_close (h : office.Deep z) : Price hush
    (difZ speed z (Actual.pact.orbit z) - difZ speedOld z (pact.orbit z)) :=
  carry present.speed past.speed speed_close (by price []) (by price []) h
    (present.orbit.price h) (orbit_close h)

end

/-- Foot with actual physical equator. -/
structure Hatch (z : TS K) : Prop where
  deep : office.Deep z
  foot : z.foot = z
  zero : lat (Actual.proj z) = 0

namespace Hatch
variable (h : Hatch z)
include h

omit [Registered] [OK] in
theorem rail : Rail (Actual.proj z) := ⟨h.zero, by rw [present.p h.deep, ← h.foot]; rfl⟩

omit [Registered] [OK] in
theorem flat : office.Flat (Actual.proj z) := present.flat h.deep

omit [Registered] [OK] in
theorem crossed : lat z = py (gradTS Actual.pact.A (Actual.proj z)) := by
  have q := congrArg (fun w => lat w) (present.right h.deep)
  exact q.symm.trans (show lat (Actual.proj z) + _ = _ by rw [h.zero, zero_add])

theorem bit : Price dust (lat z) := by
  rw [← sub_zero (lat z), h.crossed, ← (flat_angles h.flat h.rail).2]
  change Price _ ((gradTS Actual.pact.A (Actual.proj z) - gradTS pact.A (Actual.proj z)).2.2 2)
  zprice [space.gradient h.flat]

end Hatch

abbrev lip (z : TS K) := (Actual.proj z).foot

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
    [Chart] [Registered] [OK] [Actual] [Actual.OK] in
theorem dust_large : W < dust := by price []

namespace Hatch
variable (h : Hatch z)
include h

omit [Registered] [OK] in
theorem lip_deep : office.Deep (lip z) := h.flat.lower page.aperture _

theorem lip_diff : Price dust (z - lip z) := by
  have r : radial z = 3 := by rw [← h.foot]; rfl
  have p : pr₁ z = 0 := by rw [← h.foot]; rfl
  have e : lon z - lon (Actual.proj z) = pφ (gradTS Actual.pact.A (Actual.proj z)) :=
    sub_eq_iff_eq_add'.mpr (congrArg (fun w => lon w) (present.right h.deep).symm)
  have u : Price dust (lon z - lon (Actual.proj z)) := by
    rw [← sub_zero (lon z - lon (Actual.proj z)), e, ← (flat_angles h.flat h.rail).1]
    change Price _ ((gradTS Actual.pact.A (Actual.proj z) - gradTS pact.A (Actual.proj z)).2.2 0)
    zprice [space.gradient h.flat]
  simp only [price_prod_iff, price_pi_iff]
  refine ⟨?_, ?_, ?_⟩
  · change Price _ (z.1 - (Actual.proj z).1)
    rw [present.ticket_time h.deep, sub_self]; exact .zero
  · intro i; fin_cases i
    · exact u
    · change Price _ (radial z - 3); rw [r, sub_self]; exact .zero
    · change Price _ (lat z - lat (Actual.proj z)); rw [h.zero, sub_zero]; exact h.bit
  · intro i; fin_cases i <;> simp [lip, TS.foot, present.p h.deep, p]

theorem rest : Price hush (speed z) := by
  have t : Price (dust + (-W - W)) (speedOld z - speedOld (lip z)) :=
    past.speed.near office.cozy h.lip_deep dust_large h.lip_diff
  rw [stop h.lip_deep rfl h.rail.foot, sub_zero] at t
  zprice [t, show Price haze (speed z - speedOld z) from speed_close.price h.deep]

end Hatch

theorem current_close [Silo.Warden.LowTheory] : Close Actual.pact.toBooth Actual.proj := by
  intro z e
  have h := present.far_deep e.1
  have u := past_close_at h e.2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ y => Hatch.rest ⟨h, e.2, y⟩⟩
  · rw [← sub_add_sub_cancel _ (riseOld z)]
    exact ((rise_close.price h).mono (by price [])).add u.value
  · simpa only [sub_add_cancel] using (carry_rise h price_tick).add u.time
  · simpa only [sub_add_cancel] using (carry_rise h Ticket.Z_ok).add u.lon
  · intro j v p r k
    change Price _ (difZ (fun x => rise x - x.c) z v)
    rw [(present.reach.holAt office.cozy h).difZ_sub h.crown.holAt_c,
      ← sub_add_sub_cancel _ (difZ riseOld z v)]
    exact ((carry_rise h p).mono (by price [])).add (rise_tangent h e.2 j.2 p ⟨r, k⟩)
  · intro j
    simpa only [sub_add_cancel] using ((accel_close h).mono (by price [])).add (u.accel j)

/-! ### On a pair of lips -/

def tip := dpRad deltaA

def vig (z : TS K) := tip (Chart.proj z)

abbrev fee : K := massSq / spin

abbrev feeVal : ℝ := double - S

def trial (z : TS K) := riseOld z - fee * vig z

omit [Registered] in
theorem tip_ok : Fringe office.hole lowPay tip :=
  (space.a_ok.diff office.cozy (price_ep 1)).restrict office.short_flat

omit [Registered] in
theorem tip_eq (h : office.Flat z) : massSq * tip z = pr₁ (gradTS Actual.pact.A z) - keel z := by
  change massSq * difZ (fun y => massSq⁻¹ * (Actual.pact.A y - pact.A y)) z vertical =
    difZ _ _ vertical - difZ _ _ vertical
  rw [difZ_times, (present.script.hol h).difZ_sub (past.script.hol h),
    mul_inv_cancel_left₀ (by zprice [])]

theorem Hatch.span (h : Hatch z) : rise z = riseOld (lip z) - fee * tip (Actual.proj z) := by
  apply mul_left_cancel₀ Tor.spin_pos.ne'
  rw [present.span h.deep, h.zero,
    show radial z = 3 by rw [← h.foot]; rfl, mul_sub, rail_reach h.flat h.rail,
    ← mul_assoc, mul_div_cancel₀ _ Tor.spin_pos.ne', tip_eq h.flat]
  karith

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
    [Chart] [Registered] [OK] [Actual] [Actual.OK] in
theorem fee_exact : ExactPrice feeVal fee := by unfold fee; zprice []

omit [Registered] in
theorem vig_ok : Fringe office.deep lowPay vig := tip_ok.comp past.rail_map

omit [Registered] in
theorem trial_ok : Fringe office.deep 0 trial :=
  past.reach.sub (((Fringe.const fee_exact.price).mul vig_ok).mono (by price []))

abbrev micro : ℝ := 3 * (s 800 : ℝ)

theorem Hatch.accurate (h : Hatch z) : Price micro (rise z - trial (lip z)) := by
  have a : Price (dust + (lowPay - W)) (tip (Actual.proj z) - vig z) :=
    tip_ok.near office.cozy (past.land h.deep)
      dust_large ((land_close h.deep).mono (by price []))
  have b : Price (dust + (lowPay - W)) (vig z - vig (lip z)) :=
    vig_ok.near office.cozy h.lip_deep dust_large h.lip_diff
  rw [h.span, trial, sub_sub_sub_cancel_left, ← mul_sub]
  rw [← neg_sub, ← sub_add_sub_cancel _ (vig z)]
  exact (fee_exact.price.mul (a.add b).neg).mono (by price [])

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]
    [ElemTheory] [Registered] [OK] [Actual.OK] in
theorem delta_scale {a : K} (ha : a ≠ 0) : deltaA (z.rise a) = a * deltaA z := by
  simp only [deltaA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Testament.A, rehom_rise _ _ ha, ← mul_sub]
  karith

omit [Registered] in
theorem tip_scale {a : K} (ha : 0 < a) (h : office.Flat ((Motion.scale ha).act z)) :
    tip ((Motion.scale ha).act z) = tip z := by
  rw [Motion.act_scale] at h ⊢
  exact congrArg (fun v => pr₁ v) (gradTS_rise ha.ne' (space.a_ok.holAt office.cozy h).hasDifZ
    (Filter.Eventually.of_forall (fun _ => delta_scale ha.ne')))

theorem trial_west (h : office.Deep z) : trial z.west = trial z := by
  have a := inv_pos.mpr (neg_pos.mpr h.crown.west)
  have e : z.west = (Motion.scale a).act z := (Motion.act_scale _ a).symm
  have g : office.Deep ((Motion.scale a).act z) := by rw [← e]; exact h.west page.aperture
  unfold trial vig
  rw [e, law_reach _ h g, one_mul, old_proj_act _ h g,
    tip_scale a (by rw [← old_proj_act _ h g]; exact past.flat g)]

omit [Registered] in
theorem leak (h : office.Hole z) : difZ (half deltaA) z vertical = half tip z := by
  rw [half_dif space.a_ok (to_flat h)]
  have l : flicker.lin vertical = vertical := by
    apply TS.same <;> simp [vertical, ep, Motion.lin, flicker, Motion.sp, Motion.sx]
  rw [l]
  rfl

abbrev cant (z : TS K) (i : Fin 3) := difZ keel (Chart.proj z) (ep i)

theorem seep (h : office.Deep z) : half vig z = plink z + cant z 0 * whirlZ shadow z +
    cant z 2 * difZ shadow z (ex 2) := by
  have u := shadow_ok.hol h
  have d := ((keel_cast (past.flat h)).comp
    (show HolAt shadow _ by rw [past.right h]; exact u)).difZ
  rw [difZ_congr (g := half deltaA) (by
    filter_upwards [office.cozy.around (past.land h)] with _ f using whisper_cast f),
    leak (past.land h),
    past.right h, u.difZ_dir_add, u.difZ_dir_add, u.difZ_dir_smul, u.difZ_dir_smul] at d
  rw [half, vig, vig, old_proj_act _ h (latFlip h)]
  exact d

omit [Actual.OK] in
theorem billow (h : office.Deep z) : trial z - trial (flicker.act z) = fee * (-2 * half vig z) := by
  rw [trial, trial, law_reach _ h (latFlip h), one_mul, half]; karith

structure Line (z : TS K) : Prop extends Rail z where
  deep : office.Deep z
  foot : z.foot = z
  lo : 0.23 ≤ z.c
  hi : z.c ≤ 0.25
  plus : 0 < py z

def leverage (z : TS K) := 4 / 3 * z.c * z.v

def whistle (t φ : K) := Aria.tone (size * t) ⬝ᵥ east φ

namespace Line
variable (x : Line z)
include x

section

omit [Chart] [Registered] [OK] [Actual] [Actual.OK]

omit [ElemTheory] in
theorem crown : z.Crown := x.deep.crown

theorem axis : z.U = (-z.c) • Z + z.v • ex 2 := by
  have a := x.crown.longitude_U
  have b := x.crown.y_U
  have d := x.crown.py_U
  simp [x.equator, u] at a b d
  apply TS.same <;> simp [TS.Z, TS.of, ex, a, b, d, x.crown.pp_U, x.crown.pr_U, x.crown.r_U]
  rfl

omit [ElemTheory]

theorem swift : 0.9 ≤ z.v := by
  have h := x.crown
  have b := h.v_mul
  rw [x.equator, K.cos_zero, one_mul] at b
  have p : 0 < z.v := pos_of_mul_pos_left (by rw [b]; exact x.plus) h.I_pos.le
  have e := h.c_sq
  rw [x.equator, K.cos_zero] at e
  rw [← sq_le_sq₀ (by karith) p.le]
  karith [e, pow_le_pow_left₀ h.c_pos.le x.hi 2]

theorem v_exact : ExactPrice 0 z.v := by zprice +sign [x.swift, x.crown.v_price]

theorem py_exact : ExactPrice 0 (py z) := by
  have t := x.crown.v_mul
  rw [x.equator, K.cos_zero, one_mul] at t
  rw [← t]; zprice [x.v_exact, x.crown.I_exact]

theorem lever : leverage z ∈ Icc 0.25 0.34 := by
  unfold leverage
  have p : 0 ≤ z.v := by karith [x.swift]
  constructor
  · karith [x.lo * p, x.swift]
  · karith [x.hi * p, le_trans (le_abs_self _) x.crown.v_le]

theorem pedal_zero : pedal z = 0 := by simp [pedal, patter, face, levelRay, pole, u, x.equator]

theorem chord_eq : chord z = z.v * (-z.c * whistle z.1 (lon z)) := by
  have t : sprint z = (-z.c) • east (lon z) + z.v • pole :=
    by simp [sprint, vee, zip, x.equator, meridian, u]
  have u : fret z ⬝ᵥ pole = 0 :=
    by simp [dotProduct, Fin.sum_univ_succ, pole, fret, Aria.Sound.horizontal]
  rw [chord, patter, t, dotProduct_add, dotProduct_smul, dotProduct_smul, u]
  simp [east, pole, fret, whistle]

theorem reply (η : K) : -2 * responseP η z = η * (leverage z * whistle z.1 (lon z)) := by
  rw [responseP, x.pedal_zero, x.chord_eq, leverage]
  karith

end

variable [Silo.Warden.LowTheory]

omit [Actual] [Actual.OK] in
theorem tilt {i : Fin 3} (t : (ep i : TS K).Tangent) : Price S (cant z i) := by
  refine keel_price (past.flat x.deep) (old_proj_rail x.deep x.toRail).1 ?_ rfl t (price_ep i)
  change (Chart.proj z).foot.c ≤ _
  rw [old_foot x.deep x.toRail, x.foot]
  karith [x.hi]

variable [IntegrationTheory] [GenericTheory] {η : K} (a : Loudspeaker η)
include a

theorem leak_price : Price quiet (half vig z - responseP η z) := by
  have v := a.plays
  have p := v.axial x.deep x.foot
  have d : Price (quiet - S) (difZ shadow z (ex 2)) := by
    have u := v.whisk x.deep x.foot
    have g := shadow_ok.hol x.deep
    rw [whirl, x.axis, g.difZ_dir_add, g.difZ_dir_smul, g.difZ_dir_smul] at u
    dsimp only [whirlZ] at p
    zprice [p, u, x.v_exact, x.crown.c_exact]
  rw [seep x.deep, add_sub_right_comm, add_sub_right_comm (plink z)]
  have s : Price quiet (plink z - responseP η z) := v.normal.2 x.deep x.foot
  zprice [s, p, d, x.tilt (i := 0) ⟨rfl, rfl⟩, x.tilt (i := 2) ⟨rfl, rfl⟩]

theorem trick : Price (feeVal + quiet)
    (trial z - trial (flicker.act z) - fee * η * (leverage z * whistle z.1 (lon z))) := by
  rw [billow x.deep, mul_assoc, ← x.reply, ← mul_sub, ← mul_sub]
  zprice [x.leak_price a, fee_exact]

end Line

abbrev sightline (z : TS K) := (lip z).west

abbrev veil : ℝ := dust + dust

namespace Hatch
variable (h : Hatch z)
include h

theorem trial_est : Price micro (rise z - trial (sightline z)) := by
  rw [trial_west h.lip_deep]
  exact h.accurate

section

omit [Registered] [OK]

theorem sight : office.Deep (sightline z) := h.lip_deep.west page.aperture

omit [ElemTheory] [Chart] [Actual.OK] in
theorem sight_zero : lat (sightline z) = 0 := h.zero

theorem sight_time : (sightline z).1 = z.1 := present.ticket_time h.deep

theorem sight_p : pφ (sightline z) = -1 := west_eq h.lip_deep.crown.west.ne

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] [Chart] [Actual.OK] h in
theorem sight_pr : pr₁ (sightline z) = 0 := mul_zero _

theorem west_pos : 0 < (-pφ (lip z))⁻¹ := inv_pos.mpr (neg_pos.mpr h.lip_deep.crown.west)

theorem sight_q : py (sightline z) = (-pφ (lip z))⁻¹ * py z := by
  change _ * py (Actual.proj z) = _
  rw [present.p h.deep]

end

theorem sight_c : Price dust ((sightline z).c - z.c) := by
  rw [sightline, west, c_rise _ h.west_pos, ← neg_sub]
  simpa only [show daylight.cost = 0 by rfl, sub_self, add_zero] using
    (fringe_c.near cozy_daylight h.lip_deep.crown (show 0 < dust by price []) h.lip_diff).neg

theorem line (plus : 0 < py z) (c : z.c ∈ Icc 0.238 0.242) : Line (sightline z) := by
  have x : ((-0.001 : K) < (sightline z).c - z.c) ∧ ((sightline z).c - z.c < 0.001) := by
    rw [← abs_lt]; zprice +sign [h.sight_c]
  exact ⟨⟨h.sight_zero, sight_pr⟩, h.sight,
    by rw [sightline, west, foot_rise]; rfl, by karith [x.1, c.1], by karith [x.2, c.2],
    by rw [h.sight_q]; exact mul_pos h.west_pos plus⟩

theorem q_error : Price veil (py (sightline z) ^ 2 - (z.c⁻¹ ^ 2 - 1)) := by
  have k := h.deep.crown
  have i : z.c⁻¹ = z.I / (-pφ z) := inv_div ..
  have e : py (sightline z) ^ 2 - (z.c⁻¹ ^ 2 - 1) = -(K.sin (lat z) ^ 2 / K.cos (lat z) ^ 2) := by
    have a : pφ (lip z) = pφ z := congrFun (present.p h.deep) 0
    rw [h.sight_q, a, i, div_pow, I_sq]
    have b := k.cos_pos
    have d := k.west.ne
    field_simp
    karith [K.sin_sq_add_cos_sq (lat z) * ((pφ z) ^ 2)]
  rw [e]
  zprice [h.bit.of_abs_le (K.abs_sin_le_abs _), k.cos_low]

end Hatch

section
variable {w : TS K} {t c φ : K}

/-- Opposite crossings. -/
structure Pair (t c φ : K) (z w : TS K) : Prop where
  band : c ∈ Icc 0.238 0.242
  e : Actual.pact.CutAt Actual.proj t c φ z
  g : Actual.pact.CutAt Actual.proj t c φ w
  plus : 0 < py z
  minus : py w < 0

namespace Pair
variable (p : Pair t c φ z w)
include p

omit [ElemTheory] [Registered] [OK] in
theorem left : Hatch z := ⟨present.far_deep p.e.belt.1, p.e.belt.2, p.e.equator⟩

omit [ElemTheory] [Registered] [OK] in
theorem right : Hatch w := ⟨present.far_deep p.g.belt.1, p.g.belt.2, p.g.equator⟩

theorem line : Line (sightline z) := p.left.line p.plus (by rw [p.e.label]; exact p.band)

theorem ray : Price veil (py (sightline z) + py (sightline w)) := by
  have u : py (sightline w) < 0 :=
    by rw [p.right.sight_q]; exact mul_neg_of_pos_of_neg p.right.west_pos p.minus
  have n : Low 0 (py (sightline z) - py (sightline w)) := p.line.py_exact.low.of_abs_le (by
    rw [abs_of_pos p.line.plus]
    exact le_trans (by karith [u]) (le_abs_self _))
  have l := p.left.q_error
  have r := p.right.q_error
  rw [p.e.label] at l
  rw [p.g.label] at r
  have k := l.sub r
  rw [sub_sub_sub_cancel_right, sq_sub_sq] at k
  zprice [k, n]

theorem rays : Price veil (sightline w - flicker.act (sightline z)) := by
  have t0 : (sightline w).1 = (sightline z).1 := by
    rw [p.left.sight_time, p.right.sight_time, p.e.time, p.g.time]
  have l : lon (sightline w) = lon (sightline z) := p.g.lon.trans p.e.lon.symm
  have r : radial (sightline w) = radial (sightline z) := rfl
  have e : sightline w - flicker.act (sightline z) =
      (py (sightline z) + py (sightline w)) • ep 2 := by
    apply TS.same
    all_goals simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Motion.t_act, Motion.φ_act, Motion.r_act,
      Motion.y_act, Motion.pφ_act, Motion.pr_act, Motion.py_act]
    all_goals simp [flicker, ep, p.left.sight_zero, p.right.sight_zero,
      p.left.sight_p, p.right.sight_p, Hatch.sight_pr,
      t0, l, r, add_comm]
  rw [e]
  exact (p.ray.smul (price_ep 2)).mono (by price [])

theorem other : Price micro (rise w - trial (flicker.act (sightline z))) := by
  rw [← sub_add_sub_cancel _ (trial (sightline w))]
  exact p.right.trial_est.add
    ((trial_ok.near office.cozy (latFlip p.line.deep) (show W < veil by price []) p.rays).mono
      (show micro ≤ veil + (0 - W) by price []))

theorem strike [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory] {η : K}
    (a : Loudspeaker η) :
    Price (feeVal + quiet)
      (rise z - rise w - fee * η * (leverage (sightline z) * whistle t φ)) := by
  have h := p.line.trick a
  rw [p.left.sight_time, p.e.time, show lon (sightline z) = φ from p.e.lon] at h
  rw [← sub_add_sub_cancel _ (trial (sightline z) - trial (flicker.act (sightline z))),
    sub_sub_sub_comm]
  exact ((p.left.trial_est.sub p.other).mono (by price [])).add h

end Pair
end
end

/-! ### Capturing both a peak time and an angular sector -/

abbrev vol (t : K) := Aria.loud (size * t)

abbrev ceiling : ℝ := (s 600 : ℝ) + c 171

structure Summit (t : K) : Prop where
  peak (u : K) : vol u ≤ 2 * vol t

section

omit [Aurora.Sound] [ElemTheory]
section

omit [ArcTheory]

omit [Aurora] [Aria] [Aria.Sound] in
theorem size_ne : size ≠ 0 := by zprice []

theorem summit : ∃ t, Summit t := by
  obtain ⟨t, h⟩ := Aria.Sound.peak
  refine ⟨t / size, ⟨fun u => ?_⟩⟩
  unfold vol; rw [mul_div_cancel₀ _ size_ne]; exact h _

theorem vol_price (t : K) : Price note (vol t) :=
  by unfold vol Aria.loud; zprice [Aria.Sound.price (size * t)]

omit [Aurora] [Aria.Sound] in
theorem vol_nn (t : K) : 0 ≤ vol t := K.sqrt_nonneg _

theorem loudness (t φ : K) : whistle t φ ^ 2 + whistle t (φ + K.pi / 2) ^ 2 = vol t ^ 2 := by
  rw [vol, Aria.loud, K.sq_sqrt]
  swap
  · exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  simp [whistle, east, dotProduct, Fin.sum_univ_succ, Aria.Sound.horizontal,
    K.cos_add, K.sin_add, K.cos_pi_div_two, K.sin_pi_div_two]
  karith [K.sin_sq_add_cos_sq φ * ((Aria.tone (size * t) 0) ^ 2 + (Aria.tone (size * t) 1) ^ 2)]

theorem hiss (t φ : K) : |whistle t φ| ≤ vol t := by
  rw [← sq_le_sq₀ (abs_nonneg _) (vol_nn _), sq_abs, ← loudness t φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [Aurora] [Aria.Sound] in
theorem riff (t φ θ : K) : whistle t (φ + θ) =
    K.cos θ * whistle t φ + K.sin θ * whistle t (φ + K.pi / 2) := by
  simp [whistle, east, dotProduct, Fin.sum_univ_succ, K.cos_add,
    K.sin_add, K.cos_pi_div_two, K.sin_pi_div_two]
  karith

theorem angular (t φ θ : K) : |whistle t (φ + θ) - whistle t φ| ≤ 2 * |θ| * vol t := by
  have a : |K.cos θ - 1| ≤ |θ| := by simpa using K.abs_cos_sub_cos_le θ 0
  have b := K.abs_sin_le_abs θ
  rw [riff, add_sub_right_comm, ← sub_one_mul, two_mul, add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul a (hiss ..) (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul b (hiss ..) (abs_nonneg _) (abs_nonneg _))

theorem sector (t : K) : ∃ φ, whistle t φ ≤ -(vol t) / 2 := by
  by_contra! n
  have h (φ : K) : whistle t φ ^ 2 < (vol t / 2) ^ 2 := by
    have a := n (φ + K.pi)
    rw [riff, K.cos_pi, K.sin_pi] at a
    exact sq_lt_sq' (by karith [n φ]) (by karith [a])
  karith [h 0, h (0 + K.pi / 2), loudness t 0, sq_nonneg (vol t)]

end

variable {t u : K}

theorem fee_time (h : |size * (u - t)| ≤ mon (s 350)) (φ : K) :
    Price quiet (whistle u φ - whistle t φ) := by
  unfold whistle; rw [← sub_dotProduct]
  have p : Price (s 350) (size * u - size * t) := by
    rw [← mul_sub]
    exact (show Price (s 350) (mon (s 350)) by zprice []).of_abs_le (h.trans (le_abs_self _))
  have d : size * u ∈ disc (c 190) (size * t) := by change High _ _; zprice [p]
  have b : Price 0 (east φ) :=
    by rw [price_pi_iff]; intro i; fin_cases i <;> simp [east] <;> zprice []
  zprice [(tone_hol _).price_sub_disc (fun _ _ => Aria.Sound.price _) d mem_disc_self p, b]

namespace Summit
variable (k : Summit t)
include k

omit [ArcTheory] in
theorem sound : mon ceiling ≤ 2 * vol t := by
  obtain ⟨x, h⟩ := Aria.Sound.nonzero
  refine le_trans ?_ (k.peak (x / size))
  rw [vol, mul_div_cancel₀ _ size_ne]
  exact h

omit [ArcTheory] in
theorem pos : 0 < vol t := by karith [k.sound, mon_pos ceiling]

omit [ArcTheory] in
theorem low : Low ceiling (vol t) := by zprice +sign [k.sound]

theorem window {φ ψ : K} (a : whistle t ψ ≤ -(vol t) / 2)
    (h : |size * (u - t)| ≤ mon (s 350)) (l : |φ - ψ| ≤ 0.01) :
    whistle u φ ≤ -0.45 * vol t := by
  have x : whistle u φ - whistle t φ < 0.01 * vol t := by zprice +sign [fee_time h φ, k.low, k.pos]
  have b := le_trans (le_abs_self _) (angular t ψ (φ - ψ))
  rw [add_sub_cancel] at b
  karith [x, a, b, l * k.pos, k.pos]

end Summit

omit [Aurora] [Aria] [Aria.Sound] [ArcTheory] in
theorem fee_pos : 0 < fee := div_pos (sq_pos_of_ne_zero size_ne) Tor.spin_pos

variable {η : K}

def burstSize (η t : K) := fee * η * vol t

namespace Summit
variable (k : Summit t) (a : Loudspeaker η)
include a

section

omit [ArcTheory]

theorem burst_price : Price (2 * (s 800 : ℝ) + s 600 - s 500) (burstSize η t) := by
  unfold burstSize; zprice [fee_exact, a.exact_price, vol_price t]

include k

theorem burst_pos : 0 < burstSize η t := mul_pos (mul_pos fee_pos a.pos) k.pos

theorem burst_low : Low (feeVal + ceiling) (burstSize η t) := by
  unfold burstSize; zprice [fee_exact, a.exact_price, k.low]

theorem small {r : K} (h : Price (feeVal + quiet) r) : |r| < 0.01 * burstSize η t := by
  zprice +sign [h, k.burst_pos a, k.burst_low a]

end

end Summit

/-! ### Conclusion of the split -/

theorem Summit.audible (k : Summit t) (a : Loudspeaker η) {x y l φ ψ : K} (m : l ∈ Icc 0.25 0.34)
    (b : whistle t ψ ≤ -(vol t) / 2)
    (e : Price (feeVal + quiet) (x - y - fee * η * (l * whistle u φ))) :
    |x - y| ≤ 0.9 * burstSize η t ∧
    (|size * (u - t)| ≤ mon (s 350) → |φ - ψ| ≤ 0.01 → x < y - 0.001 * burstSize η t) := by
  obtain ⟨n, p⟩ := abs_lt.mp (k.small a e)
  have lo : 0 < l := by karith [m.1]
  have d := k.burst_pos a
  have f := mul_pos fee_pos a.pos
  have g := mul_pos f lo
  unfold burstSize at d n p ⊢
  constructor
  · obtain ⟨r, s⟩ := abs_le.mp ((hiss u φ).trans (k.peak u))
    rw [abs_le]; constructor
    · karith [n, r * g, m.2 * d, d]
    · karith [p, s * g, m.2 * d, d]
  · intro h j
    karith [p, k.window b h j * g, m.1 * d, d]

end

variable [Chart] [Registered] [OK] [Actual] [Actual.OK]
variable [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory]

theorem current_gap : Gap Actual.pact.toBooth Actual.proj := by
  obtain ⟨t, k⟩ := summit
  obtain ⟨ψ, b⟩ := sector t
  obtain ⟨η, a⟩ := setup_speaker
  refine ⟨_, t, ψ, k.burst_pos a, Summit.burst_price a, (k.burst_low a).mono (by price []), ?_⟩
  intro u c φ m z w x y v l
  have p : Pair u c φ z w := ⟨m, x, y, v, l⟩
  rw [show Actual.pact.m = size by rw [present.setup.eq]; exact Aria.Sound.m_eq]
  exact k.audible a p.line.lever b (p.strike a)

theorem clip : Clip := ⟨past_bent, past_close, current_close, current_gap⟩

end

scoped [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Orb.clip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
