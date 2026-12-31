module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunTrack

/-!
# Final fan: Driving terms and response bounds

Part of ADS demit.
* Motion: Final fan: model driving terms in the polarized solve, and their inverses
* Drive: Final fan: comparing drives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
# Motion: Final fan: model driving terms in the polarized solve, and their inverses

Part of the axial solver of Run.Core. We have two driving terms:
* `motion` is longitudinal on a pure leg or on the old stationary (η-average)
  mode; an imaginary scalar multiplier on a side leg; and the irrelevant
  identity on mixed (both input polarization and solved polarization vanish).
* `flutter` is the model for old modes oscillating in η; a multiple of the
  η derivative. Its inverse kills the mean. We use it on **all modes of the
  old clause together**, not actually projecting to oscillatory modes (the
  mean is handled separately with `motion`).

Also here: combine them into the iteration operator `Trolley.out`.

Both inverses take waveform to waveform and we've made provision for the
slot rules and extinction; see Run.Track. Here we also compute their prices.

-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

section
open Pin
open scoped ComplexConjugate

/-! ## Velocity, dot product -/

variable [Zoom]

def flatWay (z x : K) : KV 4 := - (Glass.plane *ᵥ rayMom z x)

theorem flatWay_vals (z x) : flatWay z x = ![(z^2+x^2)/2, z, x, 1] := by
  rw [flatWay, Reed.plane_vec]
  ext i
  fin_cases i <;> simp [rayMom]

theorem price_flatWay {z x} (g : Price 0 z) (k : Price 0 x) : Price 0 (flatWay z x) := by
  simpa only [zero_add, flatWay] using (plane_price.mulVec (price_rayMom g k)).neg

private theorem lift_rayMom {A R : Type} [Reps A R] {z x : A → K}
    (g : Lifts z) (k : Lifts x) : Lifts (fun i => rayMom (z i) (x i)) := by
  apply LiftsOn.pi; intro j
  fin_cases j <;> simp [rayMom, div_eq_mul_inv]
  · exact .const _
  · exact g.neg
  · exact k.neg
  · exact ((g.pow 2).add (k.pow 2)).mul (.const _)

variable [Request] [Design] [Forecast] (p : SetUp)

/-- Signed dot for the imaginary multiplier (the negative of δ/weight). -/
def sideDot (t : p.S.Tx) (i : Leg) : K :=
  Stage.oldMom p.C (p.S.onRay t) ⬝ᵥ flatWay (p.S.vz (p.S.onRay t)) (p.S.vx t i)

theorem weighted_dot (t i) :
    p.S.weight i * p.sideDot t i = - p.S.delta t i := by
  have m : p.S.mom t i =
      p.S.weight i • rayMom (p.S.vz (p.S.onRay t)) (p.S.vx t i) := by
    rw [rayMom_eq, Stage.beam, SW.Rosen.mom, one_smul]; rfl
  rw [Stage.delta, Tree.dot, ← Reed.plane_flat, Matrix.inv_eq_left_inv Reed.plane_square,
    m, Matrix.mulVec_smul, dotProduct_smul, sideDot, flatWay, dotProduct_neg, mul_neg, smul_eq_mul]

/-! ## Coefficients -/

/-- Flat second-clock slip on old rays. -/
def tickSlip (c : p.S.Clause) : K := -p.S.slope (p.pane c) * p.S.yaw (p.S.ray c)

abbrev slipLog := tilt p.t.y - hiss p.t.y

def slideVel (c : p.S.Clause) : K :=
  match p.role c with
  | .leg t i _ => p.S.vx t i
  | _ => p.oldVel c

def motor (c : p.S.Clause) : KC :=
  match p.role c with
  | .side t i _ => KC.I * (dial (p.over c) : KC) * p.sideDot t i
  | _ => 1

/-- Driving-term order on the main mode (negative or zero). -/
def motorLog (c : p.S.Clause) : ℝ :=
  match p.role c with
  | .side .. => - logPitch (dial (p.over c))
  | _ => 0

variable {p} {c : p.S.Clause} {t : p.S.Tx} {i : Leg} {n : ℤ}

theorem motor_side (e : p.role c = .side t i n) :
    p.motor c = KC.I * (dial (p.over c) : KC) * p.sideDot t i := by
  rw [motor, e]

theorem motorLog_side (e : p.role c = .side t i n) :
    p.motorLog c = - logPitch (dial (p.over c)) := by rw [motorLog, e]

namespace OK
variable (h : p.OK)
include h

theorem dot_eq (t i) : p.sideDot t i = - p.S.delta t i / p.S.weight i :=
  (eq_div_iff (h.ready.stage.bank.weight i).ne_zero).mpr (by rw [mul_comm, weighted_dot])

theorem dot_exact (t i) : ExactPrice 0 (p.sideDot t i) := by
  simpa [h.dot_eq] using (h.ready.stage.gaps.delta t i).neg.div (h.ready.stage.bank.weight i)

theorem tickSlip_exact (c) : ExactPrice p.slipLog (p.tickSlip c) := by
  rw [slipLog, sub_eq_add_neg, add_comm]
  exact (h.ready.geometry _ (h.ready.cast.eye (p.S.ray c))).exact_slope.neg.mul
    (h.ready.sound.yaw _)

theorem dial_side (e : p.role c = .side t i n) :
    Nearby (old p.t.y) (dial (p.over c)) :=
  ⟨(h.side_over e).price, (h.side_over e).low⟩

theorem dial_exact (e : p.role c = .side t i n) :
    ExactPrice (p.motorLog c) (dial (p.over c)) := by
  rw [motorLog_side e]
  exact exact_pitch (h.dial_side e).ne

theorem order_side (e : p.role c = .side t i n) :
    -1.01*old p.t.y ≤ p.motorLog c ∧ p.motorLog c ≤ -0.99*old p.t.y := by
  rw [motorLog_side e, neg_mul, neg_mul, neg_le_neg_iff, neg_le_neg_iff]
  exact (h.dial_side e).pitch.symm

theorem order_sign (c) : p.motorLog c ≤ 0 := by
  cases e : p.role c
  case side => exact (h.order_side e).2.trans (by xpay p.t.y.pos [])
  all_goals rw [motorLog, e]

theorem motor_exact (c) : ExactPrice (p.motorLog c) (p.motor c) := by
  cases e : p.role c
  case side t i _ =>
    rw [motor_side e]
    simpa using (ExactPrice.I.mul (h.dial_exact e).ofK).mul (h.dot_exact t i).ofK
  all_goals rw [motorLog, motor, e]; exact .one

theorem tickSlip_flip (c) : p.tickSlip (p.S.flip c) = p.tickSlip c := by
  unfold tickSlip pane
  rw [h.book.roster.flip_ray]

theorem slideVel_flip (c) : p.slideVel (p.S.flip c) = p.slideVel c := by
  unfold slideVel oldVel
  rw [h.role_flip, h.book.roster.flip_ray]
  cases p.role c <;> rfl

theorem motor_flip (c) : p.motor (p.S.flip c) = conj (p.motor c) := by
  have e : dial (p.over (p.S.flip c)) = -dial (p.over c) := by
    rw [dial, h.over_flip, dial]
    rw [show (-p.over c).energy = -(p.over c).energy from map_neg Phase.energyHom _, mul_neg]
  unfold motor
  rw [e, h.role_flip]
  cases p.role c <;> simp [VoiceAct.flip]

theorem lift_diagonal :
    Lifts (fun r => (p.C.pane r).A) := by
  obtain ⟨_, _, _, read, _, ok⟩ := h.ready.cast.array
  have g := (read.frame.entry 0 0).comp h.ready.cast.published.eye
    (fun r _ => h.ready.cast.eye r)
  exact g.congr fun r _ => by rw [Glass.A, Cast.pane, ok.tc _ (h.ready.cast.eye r)]

theorem lift_yaw : Lifts p.S.yaw := h.ready.velocity.sub h.ready.cast.published.vz

theorem lift_tickSlip : Lifts p.tickSlip := by
  have g := h.lift_ray.post h.lift_diagonal
  exact ((LiftsOn.const _).mul g).neg.neg.mul (h.lift_ray.post h.lift_yaw)

private theorem lift_dot (i) : Lifts (fun t => p.sideDot t i) := by
  have r : Lifts p.S.onRay :=
    (LiftsOn.id.fst.post h.ready.stage.public_.target).post h.ready.cast.published.ray
  have g := lift_rayMom (r.post h.ready.cast.published.vz) (r.post h.ready.cast.published.vx)
  have k := ((LiftsOn.const Glass.plane).mulVec (lift_rayMom (r.post h.ready.velocity)
    (h.ready.stage.public_.vx i))).neg
  simp only [sideDot, Stage.oldMom, ← rayMom_eq, dotProduct, flatWay]
  exact .sum (fun j _ => (g.apply j).mul (k.apply j))

theorem lift_slideVel : Lifts p.slideVel := by
  apply h.glue_role LiftsOn.id
  · exact fun s e => (h.lift_oldVel.mono s).congr fun x u => by rw [slideVel, e x u]
  · intro _ _ t k i n e
    exact (k.post (h.ready.stage.public_.vx i)).congr fun x u => by rw [slideVel, e x u]
  · exact fun s _ _ _ _ e => (h.lift_oldVel.mono s).congr fun x u => by rw [slideVel, e x u]
  · exact fun s e => (h.lift_oldVel.mono s).congr fun x u => by rw [slideVel, e x u]

theorem lift_motor : Lifts p.motor := by
  apply h.glue_role LiftsOn.id
  · exact fun _ e => (LiftsOn.const 1).congr fun x u => by rw [motor, e x u]
  · exact fun _ _ _ _ _ e => (LiftsOn.const 1).congr fun x u => by rw [motor, e x u]
  · intro _ s t k i n e
    have m := (LiftsOn.const KC.I).mul (h.lift_over.mono s).ofK
    exact (m.mul (k.post (h.lift_dot i)).ofK).congr fun x u => by rw [motor_side (e x u)]
  · exact fun _ e => (LiftsOn.const 1).congr fun x u => by rw [motor, e x u]

end OK

/-! ## Model terms -/

variable (p)

def motion (c : p.S.Clause) (l : Stereo) : Stereo :=
  match p.role c with
  | .old | .leg .. => jog (tangent (p.slideVel c)) l
  | _ => p.motor c • l

def rewind (c : p.S.Clause) (l : Stereo) : Stereo :=
  match p.role c with
  | .old => p.fillOld c l
  | .leg .. => p.fillLeg c (p.slideVel c) l
  | _ => (p.motor c)⁻¹ • l

def flutter (c : p.S.Clause) (l : Stereo) : Stereo :=
  (p.tickSlip c : KC) • jog cueLever l

open Classical in
def recoil (c : p.S.Clause) (l : Stereo) : Stereo :=
  if p.role c = .old then (p.tickSlip c : KC)⁻¹ • whirl l else 0

theorem rewind_sub (c l k) :
    p.rewind c (l-k) = p.rewind c l - p.rewind c k := by
  unfold rewind
  cases p.role c
  · exact fillOld_sub ..
  · exact fillLeg_sub ..
  all_goals exact smul_sub _ _ _

theorem recoil_sub (c l k) :
    p.recoil c (l-k) = p.recoil c l - p.recoil c k := by
  unfold recoil
  split
  · rw [whirl_sub, smul_sub]
  · rw [sub_self]

theorem rewind_zero (c) : p.rewind c 0 = 0 := by
  simpa using p.rewind_sub c 0 0

theorem recoil_zero (c) : p.recoil c 0 = 0 := by
  simpa using p.recoil_sub c 0 0

theorem motion_zero (c) : p.motion c 0 = 0 := by
  unfold motion; cases p.role c <;> simp [jog_zero]

theorem flutter_zero (c) : p.flutter c 0 = 0 := by simp [flutter, jog_zero]

variable {p}

theorem motion_old (e : p.role c = .old) (l) :
    p.motion c l = jog (tangent (p.oldVel c)) l := by rw [motion, slideVel, e]

theorem motion_leg (e : p.role c = .leg t i n) (l) :
    p.motion c l = jog (tangent (p.S.vx t i)) l := by rw [motion, slideVel, e]

theorem motion_side (e : p.role c = .side t i n) (l) :
    p.motion c l = p.motor c • l := by rw [motion, e]

theorem rewind_old (e : p.role c = .old) (l) :
    p.rewind c l = p.fillOld c l := by rw [rewind, e]

theorem rewind_leg (e : p.role c = .leg t i n) (l) :
    p.rewind c l = p.fillLeg c (p.S.vx t i) l := by rw [rewind, slideVel, e]

theorem rewind_side (e : p.role c = .side t i n) (l) :
    p.rewind c l = (p.motor c)⁻¹ • l := by rw [rewind, e]

theorem recoil_old (e : p.role c = .old) (l) :
    p.recoil c l = (p.tickSlip c : KC)⁻¹ • whirl l := ite_eq_left e

theorem recoil_new (e : p.role c ≠ .old) (l) : p.recoil c l = 0 := ite_eq_right e

variable {l k : Stereo}

theorem static_motion (e : p.role c = .old) (s : Static l) : Static (p.motion c l) := by
  rw [motion_old e]; exact s.jog _

theorem static_rewind (e : p.role c = .old) (s : Static l) : Static (p.rewind c l) := by
  rw [rewind_old e]; exact static_fillOld s

theorem static_flutter (s : Static l) : p.flutter c l = 0 := by
  have : jog cueLever l = 0 := by funext w; simp [cue_dif, s w]
  rw [flutter, this, smul_zero]

namespace Wax
variable (s : p.Wax c l)
include s

section
variable [ElemTheory] [ArcTheory] (h : p.OK)
include h

theorem motion_sub (t : p.Wax c k) :
    p.motion c (l-k) = p.motion c l - p.motion c k := by
  unfold SetUp.motion
  cases p.role c
  · exact s.jog_sub h t _
  · exact s.jog_sub h t _
  all_goals exact smul_sub _ _ _

theorem motion_add (t : p.Wax c k) :
    p.motion c (l+k) = p.motion c l + p.motion c k := by
  rw [← sub_eq_iff_eq_add, ← (s.add t).motion_sub h t, add_sub_cancel_right]

theorem flutter_sub (t : p.Wax c k) :
    p.flutter c (l-k) = p.flutter c l - p.flutter c k := by
  unfold SetUp.flutter
  rw [s.jog_sub h t, smul_sub]

theorem flutter_add (t : p.Wax c k) :
    p.flutter c (l+k) = p.flutter c l + p.flutter c k := by
  rw [← sub_eq_iff_eq_add, ← (s.add t).flutter_sub h t, add_sub_cancel_right]

theorem motion : p.Wax c (p.motion c l) := by
  unfold SetUp.motion
  cases p.role c
  · exact s.jog h _
  · exact s.jog h _
  all_goals exact s.smul _

theorem flutter : p.Wax c (p.flutter c l) :=
  (s.jog h _).smul _

end

variable [IntegrationTheory]

theorem rewind [ElemTheory] (h : p.OK) (lf : Lifts l) : p.Wax c (p.rewind c l) := by
  cases e : p.role c
  · rw [rewind_old e]
    exact s.fillOld h e lf
  · rw [rewind_leg e]
    exact s.fillLeg h e lf
  all_goals rw [SetUp.rewind, e]; exact s.smul _

variable [GenericTheory] {q : ℝ}

theorem price_rewind (h : p.OK) (lf : Lifts l) (u : Price (p.motorLog c + q) l) :
    Price q (p.rewind c l) := by
  have g : Price q ((p.motor c)⁻¹ • l) := by simpa using (h.motor_exact c).inv.1.smul u
  unfold SetUp.rewind
  cases e : p.role c
  · exact s.price_fillOld lf (by simpa [motorLog, e] using u)
  · exact s.price_fillLeg lf (by simpa [motorLog, e] using u) _
  all_goals exact g

theorem dust_recoil (lf : Lifts l) : SetUp.dust (p.recoil c l) = 0 := by
  by_cases e : p.role c = .old
  · rw [recoil_old e, dust_smul, s.dust_whirl e lf, smul_zero]
  · rw [recoil_new e, dust_zero]

omit [GenericTheory] in
theorem recoil (h : p.OK) (lf : Lifts l) : p.Wax c (p.recoil c l) := by
  by_cases e : p.role c = .old
  · rw [recoil_old e]
    exact (s.whirl h e lf).smul _
  · rw [recoil_new e]; exact .zero

end Wax

theorem price_recoil [IntegrationTheory] [GenericTheory] (h : p.OK) {q}
    (lf : Lifts l) (u : Price (p.slipLog + q) l) : Price q (p.recoil c l) := by
  by_cases e : p.role c = .old
  · rw [recoil_old e]
    simpa only [neg_add_cancel_left] using (h.tickSlip_exact c).ofK.inv.1.smul (price_whirl lf u)
  · rw [recoil_new e]; exact .zero

namespace DiscWax

variable {L : p.S.Clause → Stereo} (s : p.DiscWax L) (h : p.OK)
include s h

section
variable [ElemTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem motion : p.DiscWax (fun c => p.motion c (L c)) where
  wax c := (s.wax c).motion h
  lifts := by
    have a := (s.jog h (h.lift_slideVel.post lift_tangent)).lifts
    have b := (LiftsOn.id.fst.post h.lift_motor).smul s.lifts
    unfold Function.uncurry at *
    apply h.glue_role LiftsOn.id.fst
    · exact fun d e => (a.mono d).congr fun x y => by dsimp only; rw [SetUp.motion, e x y]
    · exact fun d _ _ _ _ e => (a.mono d).congr fun x y => by dsimp only; rw [SetUp.motion, e x y]
    · exact fun d _ _ _ _ e => (b.mono d).congr fun x y => by
        dsimp only; rw [SetUp.motion, e x y]; rfl
    · exact fun d e => (b.mono d).congr fun x y => by
        dsimp only; rw [SetUp.motion, e x y]; rfl

theorem flutter : p.DiscWax (fun c => p.flutter c (L c)) :=
  ⟨fun c => (s.wax c).flutter h, (LiftsOn.id.fst.post h.lift_tickSlip).ofK.smul
    (s.jog h (.const cueLever)).lifts⟩

end

variable [IntegrationTheory]

theorem recoil [GenericTheory] : p.DiscWax (fun c => p.recoil c (L c)) where
  wax c := (s.wax c).recoil h (s.lift c)
  lifts := by
    have a := (LiftsOn.id.fst.post (h.lift_tickSlip.ofK.inv
      (fun _ _ => (h.tickSlip_exact _).ofK.ne_zero))).smul (lift_whirl s.lifts)
    unfold Function.uncurry at *
    apply h.glue_old LiftsOn.id.fst
    · exact fun e => (a.mono (Set.subset_univ _)).congr fun x y => by
        dsimp only; rw [recoil_old (e x y)]; rfl
    · exact fun e => (LiftsOn.const 0).congr fun x y => by
        dsimp only; rw [recoil_new (e x y)]; rfl

theorem rewind [ElemTheory] : p.DiscWax (fun c => p.rewind c (L c)) where
  wax c := (s.wax c).rewind h (s.lift c)
  lifts := by
    have a := s.lift_fillOld h
    have b := s.lift_fillLeg h h.lift_slideVel
    have g := (LiftsOn.id.fst.post (h.lift_motor.inv
      (fun _ _ => (h.motor_exact _).ne_zero))).smul s.lifts
    unfold Function.uncurry at *
    apply h.glue_role LiftsOn.id.fst
    · exact fun d e => (a.mono d).congr fun x y => by dsimp only; rw [SetUp.rewind, e x y]
    · exact fun d _ _ _ _ e => (b.mono d).congr fun x y => by dsimp only; rw [SetUp.rewind, e x y]
    · exact fun d _ _ _ _ e => (g.mono d).congr fun x y => by
        dsimp only; rw [SetUp.rewind, e x y]; rfl
    · exact fun d e => (g.mono d).congr fun x y => by
        dsimp only; rw [SetUp.rewind, e x y]; rfl

end DiscWax

/-! ## Right inverses -/

namespace OK
variable (h : p.OK) {w : Air}
include h

theorem motion_kindle (u : p.OnAir c w) (b : p.Bright c w) (a) :
    p.motion c (p.kindle c a) w = 0 := by
  rcases p.kindle_cases c a with ⟨t, i, n, e⟩|e
  · rw [motion_leg e]
    exact jog_kindle h e u b a
  · rw [e, motion_zero]; rfl

variable [IntegrationTheory]

theorem motion_rewind_new (e : p.role c ≠ .old) (lf : Lifts l)
    (u : p.OnAir c w) (b : p.Bright c w) :
    p.motion c (p.rewind c l) w = l w := by
  have g := congrFun (smul_inv_smul₀ (h.motor_exact c).ne_zero l) w
  cases eq : p.role c with
  | old => contradiction
  | leg => rw [motion_leg eq, rewind_leg eq]; exact jog_fillLeg h u b lf _
  | side | mix => rw [motion, rewind, eq]; exact g

variable [ArcTheory] [ElemTheory]

theorem motion_rewind_old (e : p.role c = .old) (lf : Lifts l) (s : Static l) (w) :
    p.motion c (p.rewind c l) w =
      l w - p.clickOld c (w 5) • p.memoOld c l (p.punchAt c w) := by
  rw [motion_old e, rewind_old e]
  exact jog_fillOld h lf s w

omit [IntegrationTheory] in
private theorem jog_smul (s : p.Wax c l) (a : KC) (v) :
    jog v (a • l) = a • jog v l := by
  funext u
  have g := ((HasDifZ.const a).smul' ((s.center h u).hasDifZ v)).difZ
  rw [zero_smul, zero_add] at g
  exact g

theorem flutter_recoil (e : p.role c = .old) (s : p.Wax c l) (lf : Lifts l) :
    p.flutter c (p.recoil c l) = l - dust l := by
  rw [recoil_old e, flutter, h.jog_smul (s.whirl h e lf),
    smul_inv_smul₀ (h.tickSlip_exact c).ofK.ne_zero, cue_whirl s e lf]

end OK

end

/-! ## The step operator

The input triple is:
* `Y` – current value, axial metric amplitudes
* `S` – amplitudes of residual (including the exact linearized Einstein operator
  on current metric, and including all sources)
* `k` – incoming launches, in polarization space (already tapered; zero on old clauses)

`out`: next metric amplitudes.

* On the complement of the polarization space (`other`), just update by the
  principal inverse applied to -`S`.
* In polarization space, solve again the model equation from scratch, with
  launch `k`, and with driving term: model derivative at `Y` minus test of
  residual `S` (`fault`, already taking average on old clauses).
* On old clauses, also the oscillatory flavor of the solve: driving term `wobble`,
  primitive via `recoil`.

In particular we're sending an obstruction along the old rays from `fault`;
we'll separately record it.
-/

open Pane

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

structure Trolley where
  Y : p.Amp
  S : p.Amp
  k : p.S.Clause → Stereo

variable {p}

namespace Trolley

variable (b d : p.Trolley)

def fault (c : p.S.Clause) : Stereo :=
  p.motion c (p.tt c (p.matte c (b.Y c))) - p.make c (p.matte c (b.S c))

def wobble (c : p.S.Clause) : Stereo :=
  p.flutter c (p.tt c (b.Y c)) - p.make c (b.S c)

def wire (c : p.S.Clause) : Stereo :=
  b.k c + p.rewind c (b.fault c)

def whole (c : p.S.Clause) : Stereo :=
  b.wire c + p.recoil c (b.wobble c)

def other : p.Amp := fun c =>
  p.rest c (b.Y c) - p.lead c (b.S c)

def out : p.Amp := fun c =>
  b.other c + p.render c (b.whole c)

/-- Inputs with waveform regularity, gauge slice, and with `k`
launching appropriately on the bright region. -/
structure Well : Prop extends p.Dressed where
  y : p.DiscWax b.Y
  trim (c) : p.trimmed c (b.Y c)
  s : p.DiscWax b.S
  seed : p.DiscWax b.k
  mute {c} : p.role c = .old → b.k c = 0
  idle {c w} : p.OnAir c w → p.Bright c w → p.motion c (b.k c) w = 0

def Steady : Prop := b.out = b.Y

instance : Sub p.Trolley := ⟨fun b d => ⟨b.Y-d.Y, b.S-d.S, b.k-d.k⟩⟩

theorem sub_Y : (b-d).Y = b.Y-d.Y := rfl
theorem sub_S : (b-d).S = b.S-d.S := rfl
theorem sub_k : (b-d).k = b.k-d.k := rfl

theorem other_sub (c) : (b-d).other c = b.other c - d.other c := by
  simp only [other, sub_Y, sub_S, Pi.sub_apply, rest_sub, lead_sub]
  exact sub_sub_sub_comm ..

variable {c : p.S.Clause}

theorem whole_new (e : p.role c ≠ .old) : b.whole c = b.wire c := by
  rw [whole, recoil_new e, add_zero]

theorem static_fault (e : p.role c = .old) : Static (b.fault c) := by
  rw [fault, matte_old e, matte_old e, ← dust_tt, ← dust_make]
  exact (static_motion e static_dust).sub static_dust

theorem matte_other (c) :
    p.matte c (b.other c) = p.rest c (p.matte c (b.Y c)) - p.lead c (p.matte c (b.S c)) := by
  unfold other matte
  split
  · rw [dust_sub, dust_rest, dust_lead]
  · rfl

namespace Well

variable {b d} (g : b.Well)
include g

theorem wire_old (e : p.role c = .old) : b.wire c = p.rewind c (b.fault c) := by
  rw [wire, g.mute e, zero_add]

theorem static_wire (e : p.role c = .old) : Static (b.wire c) := by
  rw [g.wire_old e]
  exact static_rewind e (b.static_fault e)

variable [ArcTheory] [ElemTheory]

theorem sub (e : d.Well) : (b-d).Well where
  toDressed := g.toDressed
  y := g.y.sub e.y
  trim c := (g.trim c).sub (e.trim c)
  s := g.s.sub e.s
  seed := g.seed.sub e.seed
  mute q := by rw [sub_k, Pi.sub_apply, g.mute q, e.mute q, sub_self]
  idle u r := by
    rw [sub_k, Pi.sub_apply, (g.seed.wax _).motion_sub g.toOK (e.seed.wax _),
      Pi.sub_apply, g.idle u r, e.idle u r, sub_self]

variable [Factory]

theorem wobble_sub (e : d.Well) (c) :
    (b-d).wobble c = b.wobble c - d.wobble c := by
  simp only [wobble, sub_Y, sub_S, Pi.sub_apply, tt_sub, make_sub]
  rw [((g.y.wax c).tt g.toDressed).flutter_sub g.toOK ((e.y.wax c).tt g.toDressed)]
  exact sub_sub_sub_comm ..

omit [ElemTheory] in
theorem otherDisc : p.DiscWax b.other :=
  (g.y.rest g.toDressed).sub (g.s.lead g.toDressed)

variable [IntegrationTheory] [GenericTheory]

theorem fault_sub (e : d.Well) (c) :
    (b-d).fault c = b.fault c - d.fault c := by
  simp only [fault, sub_Y, sub_S, Pi.sub_apply, matte_sub, tt_sub, make_sub]
  have a := ((g.y.matte g.toOK).wax c).tt g.toDressed
  have a' := ((e.y.matte g.toOK).wax c).tt g.toDressed
  rw [a.motion_sub g.toOK a']
  exact sub_sub_sub_comm ..

theorem wire_sub (e : d.Well) (c) :
    (b-d).wire c = b.wire c - d.wire c := by
  unfold wire
  rw [sub_k, Pi.sub_apply, g.fault_sub e, rewind_sub, sub_add_sub_comm]

theorem whole_sub (e : d.Well) (c) :
    (b-d).whole c = b.whole c - d.whole c := by
  unfold whole
  rw [g.wire_sub e, g.wobble_sub e, recoil_sub, sub_add_sub_comm]

theorem out_sub (e : d.Well) : (b-d).out = b.out - d.out := by
  funext c
  simp only [Pi.sub_apply, out, g.whole_sub e, other_sub, render_sub]
  exact sub_add_sub_comm ..

variable [TransferTheory] [FilterTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem wobbleDisc : p.DiscWax b.wobble :=
  ((g.y.tt g.toDressed).flutter g.toOK).sub (g.s.make g.toDressed)

theorem faultDisc : p.DiscWax b.fault :=
  (((g.y.matte g.toOK).tt g.toDressed).motion g.toOK).sub
    ((g.s.matte g.toOK).make g.toDressed)

theorem wireDisc : p.DiscWax b.wire := g.seed.add (g.faultDisc.rewind g.toOK)

theorem wholeDisc : p.DiscWax b.whole := g.wireDisc.add (g.wobbleDisc.recoil g.toOK)

theorem outDisc : p.DiscWax b.out := g.otherDisc.add (g.wholeDisc.render g.toDressed)

theorem whole_old (e : p.role c = .old) : dust (b.whole c) = b.wire c := by
  have z := (g.wobbleDisc.wax c).dust_recoil (g.wobbleDisc.lift c)
  rw [whole, dust_add, z, (g.static_wire e).dust_self, add_zero]

theorem matte_out (c) :
    p.matte c (b.out c) = p.matte c (b.other c) + p.render c (b.wire c) := by
  unfold out matte
  split
  · rename_i m
    rw [dust_add, dust_render, g.whole_old m]
  · rename_i m
    rw [b.whole_new m]

variable [SW.Theory]

theorem trim_out (c) : p.trimmed c (b.out c) :=
  (((g.y.wax c).trim_rest g.toDressed (g.trim c)).sub
    ((g.s.wax c).trim_lead g.toDressed)).add
      ((g.wholeDisc.wax c).trim_render g.toDressed)

omit [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] [ElemTheory] in
theorem tt_other (c) : p.tt c (b.other c) = 0 := by
  rw [other, tt_sub, (g.y.wax c).tt_rest g.toDressed, (g.s.wax c).tt_lead g.toDressed, sub_self]

theorem tt_out (s : p.sec c = true) : p.tt c (b.out c) = b.whole c := by
  rw [out, tt_add, g.tt_other, (g.wholeDisc.wax c).tt_render g.toDressed s, zero_add]

theorem rest_out (c) : p.rest c (b.out c) = b.other c := by
  rw [out, rest_add, rest_self (g.tt_other c), (g.wholeDisc.wax c).rest_render g.toDressed, add_zero]

theorem matte_rest_out (c) : p.rest c (p.matte c (b.out c)) = p.matte c (b.other c) := by
  rw [← g.rest_out]
  unfold matte
  split
  · rw [dust_rest]
  · rfl

/-! ## Equations at a fixed point -/

variable (k : b.Steady)
include k

theorem lead_zero_at (c) : p.lead c (b.S c) = 0 := by
  have j := g.rest_out c
  rw [k, other] at j
  exact sub_eq_self.mp j.symm

theorem make_new (e : p.role c ≠ .old) (s : p.sec c = true)
    {w} (u : p.OnAir c w) (r : p.Bright c w) : p.make c (b.S c) w = 0 := by
  have j := g.tt_out s
  rw [k, b.whole_new e, wire] at j
  have m : p.motion c (p.tt c (b.Y c)) w = b.fault c w := by
    rw [j, (g.seed.wax c).motion_add g.toOK ((g.faultDisc.rewind g.toOK).wax c)]
    rw [Pi.add_apply, g.idle u r, g.toOK.motion_rewind_new e (g.faultDisc.lift c) u r, zero_add]
  rw [fault, matte_id e, matte_id e, Pi.sub_apply] at m
  exact sub_eq_self.mp m.symm

/-- The flutter solve leaves a residual independent of the second clock. -/
theorem make_static (e : p.role c = .old) : Static (p.make c (b.S c)) := by
  have s : p.sec c = true := by rw [sec, e]; rfl
  have j := g.tt_out s
  rw [k, whole] at j
  have m : p.flutter c (p.tt c (b.Y c)) = b.wobble c - dust (b.wobble c) := by
    rw [j, (g.wireDisc.wax c).flutter_add g.toOK ((g.wobbleDisc.recoil g.toOK).wax c),
      static_flutter (g.static_wire e), zero_add]
    exact g.toOK.flutter_recoil e (g.wobbleDisc.wax c) (g.wobbleDisc.lift c)
  have z : p.make c (b.S c) + dust (b.wobble c) = 0 := by
    apply sub_eq_self.mp
    rw [← sub_sub]
    exact m.symm
  rw [eq_neg_of_add_eq_zero_left z]
  intro w x
  rw [Pi.neg_apply, Pi.neg_apply, static_dust]

/-- The residual is read exactly from the mean equation and hinge correction. -/
theorem make_old (e : p.role c = .old) (w) :
    p.make c (b.S c) w =
      -(p.clickOld c (w 5) • p.memoOld c (b.fault c) (p.punchAt c w)) := by
  have s : p.sec c = true := by rw [sec, e]; rfl
  have j : p.tt c (p.matte c (b.Y c)) = p.rewind c (b.fault c) := by
    rw [matte_old e, ← dust_tt]
    have f := g.tt_out s
    rw [k] at f
    rw [f, g.whole_old e, g.wire_old e]
  have m := g.toOK.motion_rewind_old e (g.faultDisc.lift c) (b.static_fault e) w
  apply eq_neg_of_add_eq_zero_left
  rw [← (g.make_static k e).dust_self, dust_make, ← matte_old e]
  apply sub_eq_self.mp
  rw [← sub_sub]
  rw [← j] at m
  exact m.symm

end Well

end Trolley

end

/-!
# Drive: Final fan: comparing drives

Part of Run.Core. The transport part of the Window calibration involves
a physical direction (and a connection on the two polarization channels).
We estimate it against the simplified driving terms `motion` and `flutter`
above. We do this at any live microphone: an active site equipped
with a neighborhood on which one has a local measurement (`Metric` relation
of Run.RadioPt), and with a suitable calibration Window.

* New pure legs: slip of second clock nearly zero thanks to the coordination
  of the inclinations on each ray. Small error despite rapid second clock.
* Side: beat frequency dominates; motor is the corresponding multiplier,
  using the flat velocity against an old momentum.
* Old, stationary (average in second clock): slip of first clock is even
  smaller than on new pure legs.
* Old, general: rapid second-clock slip dominates; this is `flutter`.

-/

open ZoomCalc T.Glide E.Place
open scoped Matrix

section

open Pane Pin

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Calibration gain. -/
abbrev refund : ℝ := 10^5 * p.pulseFee

abbrev legGain : ℝ := 0.5 * tilt p.t.y

abbrev oldGain : ℝ := 100 * tilt p.t.y

def advance (c : p.S.Clause) : ℝ :=
  match p.role c with
  | .old => p.oldGain
  | .leg .. => p.legGain
  | _ => p.refund

theorem legGain_pos : 0 < p.legGain := by xpay p.t.y.pos []

theorem advance_range (c) : p.legGain ≤ p.advance c ∧ p.advance c ≤ p.refund := by
  unfold advance
  cases p.role c <;> dsimp only <;> xpay p.t.y.pos []

theorem advance_pos (c) : 0 < p.advance c := p.legGain_pos.trans_le (p.advance_range c).1

/-! ## Actual velocity, connection and polarizations -/

def way (c : p.S.Clause) (z : K4) : K4 :=
  -((p.reed c z).u *ᵥ p.pointer c z)

theorem cv_way (c D z) :
    cv (p.way c z) = -((p.loop c D).u z *ᵥ (p.loop c D).p z) := by
  change cv (-(_ *ᵥ _)) = -(cm (p.reed c z).u *ᵥ cv (p.pointer c z))
  funext i
  simp [cv, cm, Matrix.mulVec, dotProduct, KC.ofK_sum]

structure Facing (c : p.S.Clause) (a : ℝ) (V X : K) : Prop extends p.FlatLead c a V X where
  sec : p.sec c = true
  pos : 0 < a
  cap : a ≤ 0.1*p.t.db

abbrev oldAngle := 0.001*p.t.db

abbrev legAngle := 0.08*p.t.db

variable {p} {c : p.S.Clause} {t : p.S.Tx} {i : Leg} {n : ℤ}

theorem OK.face_old (h : p.OK) (e : p.role c = .old) :
    p.Facing c p.oldAngle (p.C.vz (p.S.ray c)) (p.oldVel c) :=
  ⟨h.old_lead e, by rw [sec, e]; rfl, by xpay p.t.y.pos [], by xpay p.t.y.pos []⟩

theorem OK.face_along (h : p.OK) (e : p.S.Along c t i n) :
    p.Facing c p.legAngle (p.S.vz (p.S.onRay t)) (p.S.vx t i) := by
  refine ⟨h.along_lead e, ?_, by xpay p.t.y.pos [], by xpay p.t.y.pos []⟩
  by_cases g : p.S.Pure c t i n
  · rw [sec, h.play_leg g]; rfl
  · rw [sec, h.play_side e g]; rfl

variable {a : ℝ} {V X : K} {z : K4}

theorem Facing.aim (f : p.Facing c a V X) (h : p.OK) {D}
    (k : (p.carrierPlate c).Ticket (p.carrierScene c D)) (hz : z ∈ Glass.patch) :
    Price a ((p.spindle c z).h - purePol (rayMom V X)) ∧
    Price a ((p.loop c D).conn z) ∧
    Price a (p.way c z - flatWay V X) := by
  have bound : a ≤ 0.79*(p.carrierPlate c).d :=
    f.cap.trans (show _ ≤ 0.79*p.t.db by xpay p.t.y.pos [])
  have target : a ≤ (p.loop c D).target := by
    unfold Axis.Window.target
    rw [ite_eq_left (show (p.loop c D).secular = true from f.sec)]
    change a ≤ p.speedLog c + 10^9*p.pulseFee
    exact f.cap.trans ((le_trans (by xpay p.t.y.pos []) (h.speed_range c).1).trans
      (le_add_of_nonneg_right (by xpay p.t.y.pos [])))
  obtain ⟨u, v, w⟩ := k.aligned f.sec a f.pos bound target (fun _ => f.close) z hz
  refine ⟨u, v, ?_⟩
  have w' : Price a (cv (p.way c z) - -cv (Glass.plane *ᵥ rayMom V X)) := by
    rw [p.cv_way c D, neg_sub_neg, ← neg_sub]
    exact w.neg
  intro i
  have u := (w' i).re
  simpa [cv, flatWay] using u

/-! ## Measurement identity -/

omit [Request] [Design] [Forecast] in
private theorem dv_sum [ArcTheory] {F : K4 → Lane} (h : HolAt F z) (v : K4) :
    difZ F z v = ∑ i, cv v i • EE.Spot.dv F z i := by
  have e : ∑ i, v i • (Pi.single i 1 : K4) = v := by
    funext j; simp [Pi.single_apply]
  conv_lhs => rw [← e]
  rw [h.difZ_dir_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.difZ_dir_smul]
  funext j
  rw [Pi.smul_apply, ← h.difZ_apply]
  rw [Algebra.smul_def]; rfl

namespace Mic
variable (m : p.Mic c)

/-- Center station values. -/
abbrev seat := m.loc m.z

def gradient := difZ m.loc m.z (p.way c m.z)

def shiftTone : KC :=
  KC.I * (↑(2*K.pi * ((p.over c).cov m.z ⬝ᵥ p.way c m.z)) : KC)

/-- The drive at the center in station representation. -/
def slideRead (l : Stereo) :=
  jog m.gradient l m.seat + m.shiftTone • l m.seat + m.win.conn m.z *ᵥ l m.seat

namespace Live
variable {m} (g : m.Live)
include g

theorem hol_loc : HolAt m.loc m.z :=
  ((g.toOK.listen_hol ..).mono (Eye.patch g.patch)).at_disc mem_disc_self

variable [ArcTheory]

omit g in
private theorem actual {y : MF} (h : HolAt (m.win.label y) m.z) :
    m.win.drive y m.z =
      difZ (m.win.label y) m.z (p.way c m.z) + m.win.conn m.z *ᵥ m.win.label y m.z := by
  rw [Axis.Window.drive, dv_sum h, p.cv_way c m.dom,
    show m.win.b m.z = -1 from rfl]
  simp only [Pi.neg_apply, neg_smul, one_smul, Finset.sum_neg_distrib]
  rfl

variable [ElemTheory]

private theorem strike_dif {l} (hol : HolAt l m.seat) :
    difZ (m.strike l) m.z (p.way c m.z) =
      p.beatSide c m.r m.z • (m.shiftTone • l m.seat + jog m.gradient l m.seat) := by
  have a := ((p.beat_dif c m.r m.z (p.way c m.z)).smul'
    ((g.hol_loc.hasDifZ _).comp hol)).difZ
  rw [smul_add, smul_smul]
  simp only [shiftTone, KC.ofK_mul, KC.ofK_ofNat, ← mul_assoc] at a ⊢
  exact a

open Filter in
theorem drive {y : MF} {l : Stereo}
    (eq : Set.EqOn (m.win.label y) (m.strike l) m.dom) (s : p.Wax c l) :
    m.win.drive y m.z = p.beatSide c m.r m.z • m.slideRead l := by
  have hol := (g.strike_reg (s.airy g.toOK _)).at_disc mem_disc_self
  have near : m.win.label y =ᶠ[nhdsZ m.z] m.strike l :=
    ((WideZ.disc _ _).near mem_disc_self).mono eq
  rw [actual (hol.congr near.symm), difZ_congr near, eq m.center, g.strike_dif (s.center g.toOK _),
    strike, Matrix.mulVec_smul, ← smul_add, slideRead, add_comm (m.shiftTone • _)]

end Live
end Mic

/-! ## Station slips -/

namespace Mic

structure Drift (m : p.Mic c) (a b : ℝ) (X E : K) : Prop where
  localTime : Price (0.89*p.t.db) (m.gradient 0)
  fixed : m.gradient 1 = 0
  first : Price (-p.firstSpeed + b) (m.gradient 2)
  second : Price (-hiss p.t.y + a) (m.gradient 3 - E)
  offset : Price a (m.gradient 4 - X)
  forward : Price a (m.gradient 5 - 1)
  conn : Price a (m.win.conn m.z)

namespace Live
variable {m : p.Mic c} (g : m.Live) [ArcTheory]
include g

theorem localTime (sw : Price 0 (p.way c m.z)) :
    Price (0.89*p.t.db) (m.gradient 0) := by
  have k := (((g.toOK.listen_hol c m.r m.v).mono (Eye.patch g.patch)).apply 0)
  have j := (k.sub (.const (m.loc m.z 0))).price_difZ_disc
    (fun y s => ((g.geo.drift_fiber g.patch (Eye.patch g.patch s) le_rfl s).apply 0).price)
    mem_disc_self sw
  have z := k.at_disc mem_disc_self
  rw [z.difZ_sub (.const _), difZ_const, sub_zero, sub_zero, zero_add, add_zero] at j
  rw [gradient, ← g.hol_loc.difZ_apply]
  exact j

theorem still : m.gradient 1 = 0 := by
  rw [gradient, ← g.hol_loc.difZ_apply]
  exact difZ_const ..

theorem first : m.gradient 2 = difZ (p.tock (p.pane c)) m.z (p.way c m.z) := by
  rw [gradient, ← g.hol_loc.difZ_apply]
  have h := (g.tock_hol.mono (Eye.patch g.patch)).at_disc mem_disc_self
  change difZ (fun x => m.r 0 + p.tock (p.pane c) x) _ _ = _
  rw [(HolAt.const _).difZ_add h, difZ_const, zero_add]

theorem second : m.gradient 3 = difZ (p.also (p.pane c)) m.z (p.way c m.z) := by
  rw [gradient, ← g.hol_loc.difZ_apply]
  have h := (g.also_hol.mono (Eye.patch g.patch)).at_disc mem_disc_self
  change difZ (fun x => m.r 1 + p.also (p.pane c) x) _ _ = _
  rw [(HolAt.const _).difZ_add h, difZ_const, zero_add]

theorem offset : m.gradient 4 = p.way c m.z 2 := by
  rw [gradient, ← g.hol_loc.difZ_apply]
  exact ((HasDifZ.id (x := m.z) (v := p.way c m.z)).apply 2).difZ

theorem forward : m.gradient 5 = p.way c m.z 3 := by
  rw [gradient, ← g.hol_loc.difZ_apply]
  exact ((HasDifZ.id (x := m.z) (v := p.way c m.z)).apply 3).difZ

theorem drift (f : p.Facing c a V X) {b} (pv : Price b V) (le : b ≤ a) :
    m.Drift a b X (p.S.slope (p.pane c) * (V - p.S.speed (p.pane c))) := by
  obtain ⟨_, con, close⟩ := f.aim g.toOK g.ticket g.patch
  have sw := (close.mono f.pos.le).add (price_flatWay f.vz f.vx)
  rw [sub_add_cancel] at sw
  rw [flatWay_vals] at close
  have second : Price a (p.way c m.z 1 - V) := close 1
  have last : Price a (p.way c m.z 3 - 1) := close 3
  refine ⟨g.localTime sw, g.still, ?_, ?_, by rw [g.offset]; exact close 2, by rw [g.forward]; exact last, con⟩
  · rw [g.first]
    have j := (second.mono le).add pv
    rw [sub_add_cancel] at j
    have k := ((g.tock_slope g.patch sw).mono (by
      apply le_trans (add_le_add le_rfl (le.trans f.cap))
      xpay p.t.y.pos [])).add (g.tempo.1.mul j)
    rw [sub_add_cancel] at k
    exact k
  · rw [g.second]
    have i := (g.speed.1.mul last).mono (show a ≤ _ from
      le_add_of_nonneg_left (by xpay p.t.y.pos []))
    rw [mul_sub, mul_one] at i
    have k := g.slope.1.mul (second.sub i)
    rw [sub_sub_sub_comm, mul_sub] at k
    have r := ((g.also_slope g.patch sw).mono (by
      apply le_trans (add_le_add le_rfl f.cap)
      xpay p.t.y.pos [])).add k
    rw [sub_add_sub_cancel] at r
    exact r

abbrev oldZ (p : SetUp) := 0.5*p.t.y.f / p.t.y.page.v 241

theorem drift_old (e : p.role c = .old) :
    m.Drift p.oldAngle (oldZ p) (p.oldVel c) (p.tickSlip c) := by
  have i := g.drift (g.toOK.face_old e) (g.ready.cast.vz _) (by xpay p.t.y.pos [])
  rw [tickSlip, neg_mul, neg_mul_eq_mul_neg, Stage.yaw, neg_sub]
  exact i

omit [ArcTheory] in
theorem along_ray (e : p.S.Along c t i n) : p.S.ray c = p.S.onRay t :=
  (g.book.roster.new e.1).1

theorem drift_along (e : p.S.Along c t i n) :
    m.Drift p.legAngle (tilt p.t.y) (p.S.vx t i) 0 := by
  have i := g.drift (g.toOK.face_along e) (g.toOK.new_vz _).1 (by xpay p.t.y.pos [])
  rw [← g.along_ray e, show p.S.vz (p.S.ray c) = p.S.speed (p.pane c) from rfl,
    sub_self, mul_zero] at i
  exact i

end Live

variable {m : p.Mic c}

/-! ## The modulating beat -/

theorem shiftMute (e : p.leadPhase c = p.S.phase c) : m.shiftTone = 0 := by
  simp [shiftTone, over, e, Phase.cov_zero]

omit [Request] [Design] [Forecast] in
private theorem dot_close {a} {v v' w w' : K4} (u : Price 0 v) (s : Price 0 w')
    (e : Price a (v - v')) (g : Price a (w - w')) :
    Price a (v ⬝ᵥ w - v' ⬝ᵥ w') := by
  rw [← sub_add_sub_cancel _ (v ⬝ᵥ w'), ← dotProduct_sub, ← sub_dotProduct]
  exact (Price.sum (fun i _ => by simpa using (u i).mul (g i))).add
    (Price.sum (fun i _ => by simpa using (e i).mul (s i)))

theorem Live.pitch_gap (g : m.Live) (e : p.role c = .side t i n) :
    Price p.oldAngle
      ((p.over c).normalized m.z ⬝ᵥ p.way c m.z - p.sideDot t i) := by
  have j := (played_side e).1
  have f := g.toOK.face_along j
  have close := (f.aim g.toOK g.ticket g.patch).2.2
  apply dot_close (g.toOK.over_norm e g.patch) (price_flatWay f.vz f.vx) _
    (close.mono (by xpay p.t.y.pos []))
  rw [← g.along_ray j, Stage.oldMom, ← rayMom_eq]
  exact (g.toOK.side_over e).plane.close _ g.patch

private theorem shift_active (g : (p.over c).energy ≠ 0) :
    m.shiftTone = KC.I * ↑(dial (p.over c)) *
      ↑((p.over c).normalized m.z ⬝ᵥ p.way c m.z) := by
  rw [mul_assoc, ← KC.ofK_mul, dial, Phase.normalized, smul_dotProduct, smul_eq_mul,
    mul_assoc, mul_inv_cancel_left₀ g]; rfl

theorem Live.pitch_side (g : m.Live) (e : p.role c = .side t i n) :
    Price (p.motorLog c + p.oldAngle) (m.shiftTone - p.motor c) := by
  have d := g.toOK.dial_exact e
  rw [shift_active (right_ne_zero_of_mul d.ne_zero), motor_side e,
    ← mul_sub, ← KC.ofK_sub]
  simpa only [zero_add] using
    (ExactPrice.I.1.mul d.ofK.1).mul (g.pitch_gap e).ofK

/-! ## Error bounds -/

structure Seek (m : p.Mic c) (r : ℝ) (v : Air) (k : KC) : Prop where
  grad (i : Fin 6) : Price (p.airy i + r) ((m.gradient - v) i)
  tone : Price r (m.shiftTone - k)
  conn : Price r (m.win.conn m.z)

theorem Seek.slide [ArcTheory] [ElemTheory] {r v k}
    (e : m.Seek r v k) (g : p.OK) {l q} (w : p.Wax c l) (u : Price q l) :
    Price (r+q) (m.slideRead l - (jog v l m.seat + k • l m.seat)) := by
  have j := (w.airy g m.seat).price_difZ_box (fun y _ => u y) mem_box_self e.grad
  rw [add_comm, (w.center g _).difZ_dir_sub] at j
  rw [slideRead, add_sub_right_comm, add_sub_add_comm, ← sub_smul]
  exact (j.add (e.tone.smul (u _))).add (e.conn.mulVec (u _))

theorem Seek.mono {v k r r'} (e : m.Seek r v k) (le : r' ≤ r) : m.Seek r' v k :=
  ⟨fun i => (e.grad i).mono (by gcongr), e.tone.mono le, e.conn.mono le⟩

namespace Drift

variable {b E} (d : m.Drift a b X E)
include d

theorem seek {v r k}
    (v0 : v 0 = 0) (v1 : v 1 = 0) (v2 : v 2 = 0)
    (eta : Price (width₂ p.t.y + r) (m.gradient 3 - v 3))
    (xy : Price (extra p.t.y + r) (m.gradient 4 - v 4) ∧
      Price (extra p.t.y + r) (m.gradient 5 - v 5))
    (tone : Price r (m.shiftTone - k))
    (le : r ≤ a ∧ time p.t.y + r ≤ 0.89*p.t.db ∧
      width p.t.y + r ≤ -p.firstSpeed + b) : m.Seek r v k := by
  refine ⟨?_, tone, d.conn.mono le.1⟩
  intro i; rw [Pi.sub_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
  · rw [v0, sub_zero]; exact d.localTime.mono le.2.1
  · rw [v1, d.fixed, sub_self]; exact .zero
  · rw [v2, sub_zero]; exact d.first.mono le.2.2
  · exact eta
  · exact xy.1
  · exact xy.2

theorem stopped {r} {v : Air} (x : v 4 = 0) (y : v 5 = 0) (g : Price 0 X)
    (le : r ≤ 0) (pos : 0 ≤ a) :
    Price r (m.gradient 4 - v 4) ∧ Price r (m.gradient 5 - v 5) := by
  rw [x, y, sub_zero, sub_zero]
  have x := (d.offset.mono pos).add g
  have y := (d.forward.mono pos).add (.one)
  rw [sub_add_cancel] at x y
  exact ⟨x.mono le, y.mono le⟩

end Drift

/-- On stationary old-ray data modify the model by inserting the
exact (large) second-clock slip, without any effect. -/
def rideOld (m : p.Mic c) :=
  tangent (p.oldVel c) + Pi.single 3 (m.gradient 3)

namespace Live
variable (g : m.Live) [ArcTheory]
include g

theorem old_seek (e : p.role c = .old) : m.Seek p.oldGain m.rideOld 0 := by
  have d := g.drift_old e
  refine d.seek ?_ ?_ ?_ ?_ ?_ ?_ (by xpay p.t.y.pos [])
  · simp [rideOld, tangent]
  · simp [rideOld, tangent]
  · simp [rideOld, tangent]
  · simp [rideOld, tangent]
  · simp [rideOld, tangent]
    exact ⟨d.offset.mono (by xpay p.t.y.pos []), d.forward.mono (by xpay p.t.y.pos [])⟩
  · rw [shiftMute (leadPhase_old e), sub_self]; exact .zero

theorem flutter_seek (e : p.role c = .old) :
    m.Seek (p.slipLog+p.oldGain) (Pi.single 3 (p.tickSlip c)) 0 := by
  have d := g.drift_old e
  refine d.seek (by simp) (by simp) (by simp) ?_ ?_ ?_ (by xpay p.t.y.pos [])
  · rw [Pi.single_eq_same]
    exact d.second.mono (by xpay p.t.y.pos [])
  · exact d.stopped (by simp) (by simp) (g.oldVel_price c)
      (by xpay p.t.y.pos []) (by xpay p.t.y.pos [])
  · rw [shiftMute (leadPhase_old e), sub_self]; exact .zero

theorem leg_seek (e : p.role c = .leg t i n) :
    m.Seek p.legGain (tangent (p.S.vx t i)) 0 := by
  have d := g.drift_along (played_leg e).1
  refine d.seek rfl rfl rfl (d.second.mono (by xpay p.t.y.pos []))
    ⟨d.offset.mono (by xpay p.t.y.pos []), d.forward.mono (by xpay p.t.y.pos [])⟩
    ?_ (by xpay p.t.y.pos [])
  rw [shiftMute (leadPhase_leg e), sub_self]; exact .zero

theorem side_seek (e : p.role c = .side t i n) :
    m.Seek (p.motorLog c+p.refund) 0 (p.motor c) := by
  have j := (played_side e).1
  have d := g.drift_along j
  refine d.seek rfl rfl rfl
    (d.second.mono ?_) (d.stopped rfl rfl (g.face_along j).vx ?_ (g.face_along j).pos.le)
    ((g.pitch_side e).mono (add_le_add le_rfl (by xpay p.t.y.pos []))) ?_
  · exact (add_le_add le_rfl (add_le_add (g.order_side e).2 le_rfl)).trans (by xpay p.t.y.pos [])
  · exact (add_le_add le_rfl (add_le_add (g.order_side e).2 le_rfl)).trans (by xpay p.t.y.pos [])
  · have v := add_le_add (g.order_side e).2 (le_refl p.refund)
    refine ⟨v.trans ?_, (add_le_add le_rfl v).trans ?_, (add_le_add le_rfl v).trans ?_⟩ <;>
      xpay p.t.y.pos []

variable [ElemTheory] {l : Stereo} {q : ℝ} (w : p.Wax c l) (u : Price q l)
include w

private theorem ride (s : Static l) :
    jog m.rideOld l m.seat = jog (tangent (p.oldVel c)) l m.seat := by
  unfold rideOld
  rw [← lever_smul]
  have z : jog cueLever l m.seat = 0 := by simp [cue_dif, s m.seat]
  unfold jog at *
  rw [(w.center g.toOK _).difZ_dir_add, (w.center g.toOK _).difZ_dir_smul, z, smul_zero, add_zero]

include u

theorem trackMotion (sec : p.sec c = true) (s : p.role c = .old → Static l) :
    Price (p.motorLog c+p.advance c+q) (m.slideRead l - p.motion c l m.seat) := by
  cases e : p.role c with
  | old =>
    have j := (g.old_seek e).slide g.toOK w u
    rw [g.ride w (s e), zero_smul, add_zero] at j
    rw [motion_old e]
    simpa [motorLog, advance, e] using j
  | leg =>
    rw [motion_leg e]
    simpa [motorLog, advance, e] using (g.leg_seek e).slide g.toOK w u
  | side =>
    have j := (g.side_seek e).slide g.toOK w u
    rw [show jog 0 l m.seat = 0 by simp [jog], zero_add] at j
    rw [motion_side e, advance, e]
    exact j
  | mix => rw [sec_mix e] at sec; contradiction

theorem trackFlutter (e : p.role c = .old) :
    Price (p.slipLog+p.advance c+q) (m.slideRead l - p.flutter c l m.seat) := by
  have j := (g.flutter_seek e).slide g.toOK w u
  rw [zero_smul, add_zero, ← lever_smul, jog, (w.center g.toOK _).difZ_dir_smul] at j
  rw [← IsScalarTower.algebraMap_smul KC] at j
  rw [advance, e]
  exact j

end Live
end Mic

end

section
open Pane Pin

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-! ## Calibrated gains -/

/-- Premium in the complementary block. -/
def surcharge (c : p.S.Clause) : ℝ :=
  if p.sec c then p.rate c + 10^7*p.pulseFee else 0

structure Heavy (c : p.S.Clause) (q : ℝ) (y : Surface) : Prop where
  price : Price q y
  rest : Price (p.surcharge c + q) (p.rest c y)

/-- Metric / source pair for the homogeneous comparison on one clause: the source
is measuring the linearization at the metric input. Requires this at every
microphone; no coupling across clauses. -/
structure Wired (c : p.S.Clause) (y r : Surface) : Prop where
  wax : p.Wax c y
  trim : p.trimmed c y
  feed : p.Wax c r
  link (m : p.Mic c) :
    ∃ z : MF, (∃ u, UniformZ u z) ∧ (∀ x, (z x).IsSymm) ∧ m.Metric z y ∧
      m.Source (Raw.L p.s.Λ (p.s.venue 0) z) r

theorem surcharge_nn (c) : 0 ≤ p.surcharge c := by
  unfold surcharge
  split
  · exact add_nonneg (p.rate_pos c).le (by xpay p.t.y.pos [])
  · exact le_rfl

theorem surcharge_sec {c} (e : p.sec c = true) :
    p.surcharge c = p.rate c + 10^7*p.pulseFee := ite_eq_left e

theorem surcharge_bonus {c} (e : p.sec c = true) :
    p.bonus ≤ p.surcharge c := by
  rw [p.surcharge_sec e]
  exact (le_trans (by xpay p.t.y.pos []) (p.rate_range c).1).trans
    (le_add_of_nonneg_right (by xpay p.t.y.pos []))

variable {p} {c : p.S.Clause} {q : ℝ} {y r : Surface}

namespace Heavy

theorem zero : p.Heavy c q 0 := ⟨.zero, by rw [rest_zero]; exact .zero⟩

theorem add (a : p.Heavy c q y) (b : p.Heavy c q r) : p.Heavy c q (y+r) :=
  ⟨a.price.add b.price, by rw [rest_add]; exact a.rest.add b.rest⟩

theorem sub (a : p.Heavy c q y) (b : p.Heavy c q r) : p.Heavy c q (y-r) :=
  ⟨a.price.sub b.price, by rw [rest_sub]; exact a.rest.sub b.rest⟩

theorem mono (a : p.Heavy c q y) {v} (le : v ≤ q) : p.Heavy c v y :=
  ⟨a.price.mono le, a.rest.mono (by gcongr)⟩

theorem of_price [Factory] (h : p.Dressed) (w : p.Wax c y)
    (u : Price (p.surcharge c+q) y) : p.Heavy c q y :=
  ⟨u.mono (le_add_of_nonneg_left (p.surcharge_nn c)), w.price_rest h u⟩

theorem weight (a : p.Heavy c q y) {m : p.Mic c} (h : m.Live)
    {z} (v : m.Metric z y) : m.win.Weight m.dom q z := by
  refine h.weight v a.price fun e => ?_
  have j := a.rest
  rw [p.surcharge_sec e, add_comm] at j
  exact j

end Heavy

/-! Calibration at a microphone; applies also to a stationary average
provided it satisfies the measurement hypothesis. -/

namespace Wired

variable [ElemTheory] [ArcTheory] [Factory] [Axis.Booster]
    (j : p.Wired c y r) (h : p.Dressed) (a : p.Heavy c q y)
include j h a

theorem measured (m : p.Mic c) :
    Price (p.surcharge c+(p.refund+q)) (p.lead c r m.seat - p.rest c y m.seat) ∧
    (p.sec c = true →
      Price (p.refund+q) (p.make c r m.seat - m.slideRead (p.tt c y))) := by
  obtain ⟨z, ⟨_, u⟩, s, met, src⟩ := j.link m
  have g := h.live m
  have hol := (g.strike_reg (j.wax.airy h.toOK _)).congr (Set.EqOn.symm met)
  obtain ⟨l, n⟩ := Axis.Booster.calibrate g.good h.safety g.fits (fun _ => id)
    g.good.wide u s (soft_Y g.good hol) (g.sliced met j.trim) (a.weight g met)
  constructor
  · have i := l _ m.center
    rw [Pi.sub_apply, g.principal src m.center, g.rest met m.center, m.priced_sub] at i
    rw [← add_assoc, ← add_rotate]
    exact i
  · intro e
    have i := n e _ m.center
    rw [Pi.sub_apply, g.make src m.center,
      g.drive (fun _ hx => g.label met hx) (j.wax.tt h)] at i
    unfold Mic.strike at i
    rw [← smul_sub, beat_price] at i
    rw [add_comm]
    exact i

end Wired

theorem Wax.price_of_mic {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    [Arcs A] [SMul KC A] {f : Air → A} (s : p.Wax c f) (h : p.OK)
    (k : ∀ m : p.Mic c, Price q (f m.seat)) : Price q f := by
  intro w
  by_cases e : p.OnAir c w
  · obtain ⟨m, rfl⟩ := h.mic e
    exact k m
  · rw [s.dark e]; exact .zero

variable [ArcTheory] [Factory]

theorem Wax.empty_tt (s : p.Wax c y) (h : p.Dressed) (e : p.sec c = false) :
    p.tt c y = 0 :=
  (s.tt h).ext .zero fun u => (h.needle_clear u).empty_label e _

theorem Wax.empty_make (s : p.Wax c y) (h : p.Dressed) (e : p.sec c = false) :
    p.make c y = 0 :=
  (s.make h).ext .zero fun u => (h.needle_clear u).empty_make e _

omit [ArcTheory] [Factory] in
theorem Static.tt (s : Static y) : Static (p.tt c y) := by
  intro w x
  unfold SetUp.tt
  rw [needle_cue, s w]

namespace Wired

variable [ElemTheory] [Axis.Booster]
    (j : p.Wired c y r) (h : p.Dressed) (a : p.Heavy c q y)
include j h a

theorem gain_other :
    Price (p.surcharge c+(p.advance c+q)) (p.rest c y - p.lead c r) := by
  apply ((j.wax.rest h).sub (j.feed.lead h)).price_of_mic h.toOK
  intro m
  rw [Pi.sub_apply, ← neg_sub]
  exact (j.measured h a m).1.neg.mono
    (add_le_add le_rfl (add_le_add (p.advance_range c).2 le_rfl))

private theorem combine (e : p.sec c = true) {m : p.Mic c} {v : Lane} {b : ℝ}
    (le : b ≤ 0)
    (k : Price (b+p.advance c+q) (m.slideRead (p.tt c y) - v)) :
    Price (b+(p.advance c+q)) (v - p.make c r m.seat) := by
  have z := ((j.measured h a m).2 e).mono (add_le_add ((add_le_of_nonpos_left le).trans
    (p.advance_range c).2) le_rfl)
  rw [← add_assoc, ← neg_sub, ← sub_add_sub_cancel (p.make c r m.seat) (m.slideRead (p.tt c y))]
  exact (z.add k).neg

theorem gain_motion (s : p.role c = .old → Static y) :
    Price (p.motorLog c+(p.advance c+q)) (p.motion c (p.tt c y) - p.make c r) := by
  cases e : p.sec c
  · rw [j.wax.empty_tt h e, motion_zero, j.feed.empty_make h e, sub_self]; exact .zero
  · have w := j.wax.tt h
    exact ((w.motion h.toOK).sub (j.feed.make h)).price_of_mic h.toOK fun m =>
      j.combine h a e (h.order_sign c)
        ((h.live m).trackMotion w (j.wax.price_tt h a.price) e (fun u => (s u).tt))

theorem gain_flutter (e : p.role c = .old) :
    Price (p.slipLog+(p.advance c+q)) (p.flutter c (p.tt c y) - p.make c r) := by
  have w := j.wax.tt h
  exact ((w.flutter h.toOK).sub (j.feed.make h)).price_of_mic h.toOK fun m =>
    j.combine h a (by rw [sec, e]; rfl) (by xpay p.t.y.pos [])
      ((h.live m).trackFlutter w (j.wax.price_tt h a.price) e)

end Wired

end

/-! ## Output estimates for a step -/

section

open Pane Pin

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- How much better-priced a direct response is than the source (already
in code units). E.g. two powers of frequency on mixed. -/
def boostLog (c : p.S.Clause) : ℝ :=
  if p.sec c then p.speedLog c - p.motorLog c else 2*p.speedLog c

variable {p} {c : p.S.Clause} {q : ℝ}

namespace OK

variable (h : p.OK)
include h

theorem boost_pair (c) :
    0 ≤ p.boostLog c ∧ p.surcharge c+p.boostLog c ≤ 2*p.speedLog c := by
  have m : -p.rate c ≤ p.motorLog c := by
    have g : -p.rate c ≤ 0 := neg_nonpos.mpr (p.rate_pos c).le
    cases e : p.role c
    case side =>
      rw [rate, e]
      exact le_trans (show -(2*old p.t.y) ≤ _ by xpay p.t.y.pos []) (h.order_side e).1
    all_goals rw [motorLog, e]; exact g
  have k : 10^7*p.pulseFee ≤ p.rate c :=
    le_trans (by xpay p.t.y.pos []) (p.rate_range c).1
  unfold boostLog surcharge
  split <;> constructor <;>
    linarith only [m, k, h.speed_rate c, p.rate_pos c, h.order_sign c]

end OK

theorem matte_zero (p : SetUp) (c) : p.matte c 0 = 0 := by
  simpa using p.matte_sub c 0 0

theorem DiscWax.price_matte [IntegrationTheory] [GenericTheory]
    {A : p.Amp} (s : p.DiscWax A) (u : Price q (A c)) :
    Price q (p.matte c (A c)) := by
  unfold SetUp.matte
  split
  · exact price_dust (s.lift c) u
  · exact u

theorem Heavy.matte [IntegrationTheory] [GenericTheory] [ArcTheory] [Factory]
    {A : p.Amp} (a : p.Heavy c q (A c)) (s : p.DiscWax A) (h : p.Dressed) :
    p.Heavy c q (p.matte c (A c)) := by
  refine ⟨s.price_matte a.price, ?_⟩
  unfold SetUp.matte
  split
  · rw [← dust_rest]
    exact price_dust ((s.rest h).lift c) a.rest
  · exact a.rest

variable [ArcTheory] [Factory]

omit [ArcTheory] in
theorem Wax.boost_lead {r : Surface} (s : p.Wax c r) (h : p.Dressed)
    (u : Price (q - p.boostLog c) r) :
    Price (p.surcharge c+q) (p.lead c r) :=
  (s.price_lead h u).mono (by linarith only [(h.boost_pair c).2])

theorem Wax.boost_make {r : Surface} (s : p.Wax c r) (h : p.Dressed)
    (u : Price (q - p.boostLog c) r) :
    Price (p.motorLog c+q) (p.make c r) := by
  cases e : p.sec c
  · rw [s.empty_make h e]; exact .zero
  · exact (s.price_make h u).mono (by rw [boostLog, ite_eq_left e]; linarith only)

namespace Trolley

variable (b : p.Trolley)

structure Direct : Prop extends b.Well where
  start : b.Y = 0

structure Closed : Prop extends b.Well where
  quiet : b.k = 0
  live (c : p.S.Clause) : p.Wired c (b.Y c) (b.S c)
  matte (c : p.S.Clause) : p.Wired c (p.matte c (b.Y c)) (p.matte c (b.S c))

variable {b}

omit [Factory] [ArcTheory] in
theorem Direct.other (g : b.Direct) (c) : b.other c = -p.lead c (b.S c) := by
  rw [Trolley.other, g.start, Pi.zero_apply, rest_zero, zero_sub]

omit [Factory] [ArcTheory] in
theorem Direct.fault (g : b.Direct) (c) :
    b.fault c = -p.make c (p.matte c (b.S c)) := by
  rw [Trolley.fault, g.start, Pi.zero_apply, matte_zero, tt_zero, motion_zero, zero_sub]

omit [Factory] [ArcTheory] in
theorem Direct.wobble (g : b.Direct) (c) :
    b.wobble c = -p.make c (b.S c) := by
  rw [Trolley.wobble, g.start, Pi.zero_apply, tt_zero, flutter_zero, zero_sub]

variable [IntegrationTheory] [GenericTheory]

theorem Direct.price_fault (g : b.Direct) (u : Price (q - p.boostLog c) (p.matte c (b.S c))) :
    Price (p.motorLog c+q) (b.fault c) := by
  rw [g.fault]
  exact (((g.s.matte g.toOK).wax c).boost_make g.toDressed u).neg

variable [ElemTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem Closed.price_fault [Axis.Booster] (g : b.Closed)
    (v : p.Heavy c q (p.matte c (b.Y c))) :
    Price (p.motorLog c+(p.advance c+q)) (b.fault c) :=
  (g.matte c).gain_motion g.toDressed v (fun e => by rw [matte_old e]; exact static_dust)

variable [TransferTheory] [FilterTheory]

namespace Well

variable (g : b.Well)
include g

theorem price_wire (s : Price q (b.k c)) (f : Price (p.motorLog c+q) (b.fault c)) :
    Price q (b.wire c) :=
  s.add ((g.faultDisc.wax c).price_rewind g.toOK (g.faultDisc.lift c) f)

variable [SW.Theory]

theorem heavy_matte (s : Price q (b.k c)) (f : Price (p.motorLog c+q) (b.fault c))
    (a : Price (p.surcharge c+q) (p.matte c (b.other c))) :
    p.Heavy c q (p.matte c (b.out c)) where
  price := by
    rw [g.matte_out]
    exact (a.mono (le_add_of_nonneg_left (p.surcharge_nn c))).add
      ((g.wireDisc.wax c).price_render g.toDressed (g.price_wire s f))
  rest := by rw [g.matte_rest_out]; exact a

theorem heavy (s : Price q (b.k c)) (f : Price (p.motorLog c+q) (b.fault c))
    (a : Price (p.surcharge c+q) (b.other c))
    (w : p.role c = .old → Price (p.slipLog+q) (b.wobble c)) :
    p.Heavy c q (b.out c) where
  price := by
    have v : Price q (b.whole c) := by
      refine (g.price_wire s f).add ?_
      by_cases e : p.role c = .old
      · exact price_recoil g.toOK (g.wobbleDisc.lift c) (w e)
      · rw [recoil_new e]; exact .zero
    exact (a.mono (le_add_of_nonneg_left (p.surcharge_nn c))).add
      ((g.wholeDisc.wax c).price_render g.toDressed v)
  rest := by rw [g.rest_out]; exact a

end Well

variable [SW.Theory]

theorem Direct.value_matte (g : b.Direct)
    (k : Price q (b.k c)) (u : Price (q-p.boostLog c) (p.matte c (b.S c))) :
    p.Heavy c q (p.matte c (b.out c)) := by
  apply g.heavy_matte k (g.price_fault u)
  rw [matte_other, g.start, Pi.zero_apply, matte_zero, rest_zero, zero_sub]
  exact (((g.s.matte g.toOK).wax c).boost_lead g.toDressed u).neg

theorem Direct.value (g : b.Direct)
    (k : Price q (b.k c)) (u : Price (q-p.boostLog c) (b.S c)) :
    p.Heavy c q (b.out c) := by
  apply g.heavy k (g.price_fault (g.s.price_matte u))
  · rw [g.other]
    exact ((g.s.wax c).boost_lead g.toDressed u).neg
  · intro e
    rw [g.wobble]
    have z : p.motorLog c = 0 := by rw [motorLog, e]
    exact ((g.s.wax c).boost_make g.toDressed u).neg.mono
      (add_le_add (by rw [z]; xpay p.t.y.pos []) le_rfl)

variable [Axis.Booster]

theorem Closed.gain_matte (g : b.Closed)
    (v : p.Heavy c q (p.matte c (b.Y c))) :
    p.Heavy c (p.advance c+q) (p.matte c (b.out c)) := by
  refine g.heavy_matte (by rw [g.quiet, Pi.zero_apply]; exact .zero) (g.price_fault v) ?_
  rw [matte_other]
  exact (g.matte c).gain_other g.toDressed v

theorem Closed.gain (g : b.Closed) (v : p.Heavy c q (b.Y c)) :
    p.Heavy c (p.advance c+q) (b.out c) :=
  g.heavy (by rw [g.quiet, Pi.zero_apply]; exact .zero)
    (g.price_fault (v.matte g.y g.toDressed))
    ((g.live c).gain_other g.toDressed v)
    ((g.live c).gain_flutter g.toDressed v)

end Trolley
end

/-! ## Sharp bounds by comparison with the direct response -/

variable [Request] [Design] [Forecast] [Zoom] {p : SetUp} {c : p.S.Clause} {q : ℝ}

namespace Trolley
open Pane

/-- Comparison setting: `b` steady, `d` direct, difference is a homogeneous step. -/
structure Tour (b d : p.Trolley) : Prop extends b.Well where
  steady : b.Steady
  direct : d.Direct
  diff : (b-d).Closed
  bounded : ∃ q, Price q b.Y

namespace Tour

variable {b d : p.Trolley} (g : b.Tour d)
include g

theorem diff_Y : (b-d).Y = b.Y := by rw [sub_Y, g.direct.start, sub_zero]

variable [Factory]

theorem limited (c) : ∃ q, p.Heavy c q (b.Y c) := by
  obtain ⟨u, v⟩ := g.bounded
  exact ⟨u-p.surcharge c, .of_price g.toDressed (g.y.wax c)
    ((v c).mono (by linarith only))⟩

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
         [TransferTheory] [FilterTheory] [SW.Theory] [Axis.Booster]

theorem tail (v : p.Heavy c q (b.Y c)) :
    p.Heavy c (p.advance c+q) (b.Y c - d.out c) := by
  rw [← g.diff_Y] at v
  have k := g.diff.gain v
  rw [g.out_sub g.direct.toWell, g.steady] at k
  exact k

theorem sharp (k : Price q (d.k c)) (u : Price (q-p.boostLog c) (d.S c)) :
    p.Heavy c q (b.Y c) := by
  apply Primer.climb (p.advance_pos c) (g.limited c)
  intro i j v le lq
  have x := ((g.tail v).mono (le.trans (add_comm _ _).le)).add ((g.direct.value k u).mono lq)
  rwa [sub_add_cancel] at x

theorem tail_matte (v : p.Heavy c q (p.matte c (b.Y c))) :
    p.Heavy c (p.advance c+q) (p.matte c (b.Y c) - p.matte c (d.out c)) := by
  rw [← g.diff_Y] at v
  have k := g.diff.gain_matte v
  rw [g.out_sub g.direct.toWell, g.steady, Pi.sub_apply, matte_sub] at k
  exact k

theorem sharp_matte (k : Price q (d.k c)) (u : Price (q-p.boostLog c) (p.matte c (d.S c))) :
    p.Heavy c q (p.matte c (b.Y c)) := by
  obtain ⟨_, l⟩ := g.limited c
  have seed : ∃ q, p.Heavy c q (p.matte c (b.Y c)) := ⟨_, l.matte g.y g.toDressed⟩
  apply Primer.climb (p.advance_pos c) seed
  intro i j v le lq
  have x := ((g.tail_matte v).mono (le.trans (add_comm _ _).le)).add
    ((g.direct.value_matte k u).mono lq)
  rwa [sub_add_cancel] at x

theorem fault_tail (k : Price q (d.k c)) (u : Price (q-p.boostLog c) (p.matte c (d.S c))) :
    Price (p.motorLog c+(p.advance c+q)) (b.fault c - d.fault c) := by
  have v := g.sharp_matte k u
  rw [← g.diff_Y] at v
  rw [← g.fault_sub g.direct.toWell]
  exact g.diff.price_fault v

theorem fault_price (k : Price q (d.k c)) (u : Price (q-p.boostLog c) (d.S c)) :
    Price (p.motorLog c+q) (b.fault c) := by
  have v := g.direct.s.price_matte u
  have t := g.fault_tail k v
  rw [← sub_add_cancel (b.fault c) (d.fault c)]
  exact (t.mono (add_le_add le_rfl (le_add_of_nonneg_left (p.advance_pos c).le))).add
    (g.direct.price_fault v)

theorem silent (k : d.k c = 0) (u : d.S c = 0) :
    b.Y c = 0 ∧ b.fault c = 0 := by
  have k' q : Price q (d.k c) := by rw [k]; exact .zero
  have u' q : Price q (d.S c) := by rw [u]; exact .zero
  refine ⟨zero_of_price (fun q => (g.sharp (k' q) (u' _)).price), zero_of_price fun q => ?_⟩
  rw [show q = p.motorLog c + (q - p.motorLog c) by abel]
  exact g.fault_price (k' _) (u' _)

end Tour
end Trolley

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
