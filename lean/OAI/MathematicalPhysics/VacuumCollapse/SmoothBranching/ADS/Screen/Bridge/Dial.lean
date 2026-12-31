module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarKiosk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The body gauge

Here we describe a normalization tied to the boundary of the small
body; in contrast to the normalization in the regular problem
we now have an actual body instead of the central line. Start
with an uncontrolled solve and its picture. In particular we see
an instantaneously tilted pilot with the clock and rotation rates
contributed by the observer. Our dials recover time and orientation
(single angle) in pilot units.

The choice of **constant** shift in rotation rate is to allow
closing the final spacetime at a prescribed circuit. It can be
set to zero in the feedback analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix

/-! ## Elementary price helpers -/

-- “l/r” indicates which input has the nontrivial price.

section
variable {A B : Type} [Prices A] [Prices B] {p : ℝ} {x y : A} {z : B}

lemma pmull [Mul A] [PriceMul A] (h : Price p x) (g : Price 0 y) :
    Price p (x * y) := (h.mul g).mono (add_zero p).ge

lemma pmulr [Mul A] [PriceMul A] (h : Price 0 x) (g : Price p y) :
    Price p (x * y) := (h.mul g).mono (zero_add p).ge

lemma psmull [SMul A B] [PriceSMul A B] (h : Price p x) (g : Price 0 z) :
    Price p (x • z) := (h.smul g).mono (add_zero p).ge

lemma psmulr [SMul A B] [PriceSMul A B] (h : Price 0 x) (g : Price p z) :
    Price p (x • z) := (h.smul g).mono (zero_add p).ge

lemma recover [AddCommGroup A] [PriceGroup A] (h : Price p (x-y)) (g : Price p y) :
    Price p x := sub_add_cancel x y ▸ h.add g

variable [Zoom] {a b : K}

lemma pdivl (h : Price p a) (g : Low 0 b) :
    Price p (a/b) := (h.div g).mono (sub_zero p).ge

lemma exact_one (h : High 0 (a-1)) : ExactPrice 0 a :=
  add_sub_cancel 1 a ▸ ExactPrice.one.add h

lemma positive (h : High 0 (a-1)) : 0 < a := by
  have e := (abs_lt.mp (h.abs_lt ExactPrice.one.low)).1
  rwa [abs_one, lt_sub_iff_add_lt, neg_add_cancel] at e

end

section
variable [Zoom] {x : K} {p : ℝ}

lemma two : ExactPrice 0 (2 : K) := by zprice []

lemma cos_price (h : Price p x) : Price (2*p) (K.cos x - 1) := by
  have e := K.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  rw [e, sub_sub_cancel_left]
  have hs := (pdivl h two.low).of_abs_le (K.abs_sin_le_abs _)
  exact (pmulr two.price ((hs.pow 2).mono (by rw [Nat.cast_ofNat]))).neg

lemma atan_price (h : Price p x) : Price (3*p) (2*K.arctan (x/2) - x) := by
  have hh := pdivl h two.low
  have ha := hh.of_abs_le (K.abs_arctan_le_abs _)
  have hs : Price (3*p) (K.sin (K.arctan (x/2)) - x/2) := by
    rw [K.sin_arctan', ← mul_sub_one]
    exact (hh.mul (cos_price ha)).mono (by rarith)
  simpa only [mul_sub, mul_div_cancel₀ x two_ne_zero] using
    pmulr two.price (ha.sub_sin.sub_trans hs)

/-- Dividing an arc by any constant. -/
lemma arc_div {f : K → K} (h : Arc f) (c : K) : Arc (fun z => f z / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

end

/-! ## Inverse for a small adjustment on a line -/

namespace Pad
variable [Zoom]

/-- Data for `x ↦ a x + c f x`. -/
structure Good (a : K) (f : K → K) (r p : ℝ) : Prop where
  scale : ExactPrice 0 a
  gap : r < p
  cost (x) : Price p (f x)
  hol (x) : Hol f (disc r x)
  lift : Lifts f

def step (a : K) (f : K → K) (c y x : K) : K :=
  y/a - (c/a) * f x

def back (r : ℝ) (a : K) (f : K → K) (c y : K) : K :=
  fixedZ (step a f c y) (disc r (y/a))

namespace Good
variable [ArcTheory] {a : K} {f : K → K} {r p : ℝ} (h : Good a f r p) {c : K}
include h

theorem basin (hc : Price 0 c) (y) :
    BasinZ (step a f c y) (disc r (y/a)) := by
  apply BasinZ.of_hol _ _ h.gap
  · exact (Hol.const _).sub ((Hol.const _).mul (h.hol _))
  · intro x _
    rw [step, sub_sub_cancel_left]
    zprice [h.scale, hc, h.cost x]

theorem err (hc : Price 0 c) (y) :
    Price p (back r a f c y - y/a) := by
  let x := back r a f c y
  change Price p (x - _)
  rw [← show step a f c y x = x from (h.basin hc y).fixed,
    step, sub_sub_cancel_left]
  zprice [h.scale, hc, h.cost x]

theorem fw (hc : Price 0 c) (y) :
    a * back r a f c y + c * f (back r a f c y) = y := by
  have e : step a f c y (back r a f c y) = back r a f c y := (h.basin hc y).fixed
  unfold step at e
  have := h.scale.ne_zero
  field_simp at e
  linear_combination -e

theorem bw (hc : Price 0 c) (x) :
    back r a f c (a*x + c*f x) = x := by
  have e : step a f c (a*x + c*f x) x = x := by
    have := h.scale.ne_zero
    unfold step
    field_simp
    ring
  apply (h.basin hc _).eq _ e
  conv => rhs; rw [← e]
  change High r (step _ _ _ _ _ - _)
  rw [step, sub_sub_cancel_left]
  zprice [h.scale, hc, h.cost x, h.gap]

theorem arc {c y : K → K} (hc : Arc c) (hy : Arc y)
    (hc' : ∀ z ∈ delta, Price 0 (c z))
    {s} (hy' : Set.MapsTo y delta (disc r s)) :
    Arc (fun z => back r a f (c z) (y z)) := by
  have ay : Arc (fun z => y z / a) := by
    simp only [div_eq_mul_inv]; exact hy.mul (.const _)
  have ac : Arc (fun z => c z / a) := by
    simp only [div_eq_mul_inv]; exact hc.mul (.const _)
  refine arc_fixedZ (fun z hz => h.basin (hc' _ hz) _)
    ⟨_, ay, fun _ _ => mem_disc_self⟩ fun v av hv => ?_
  exact ay.sub (ac.mul (h.hol (s/a) av fun z hz =>
    High.sub_trans (hv z hz) (by rw [← sub_div]; zprice [hy' hz, h.scale])))

theorem lifts [GenericTheory] {A R : Type} [Reps A R] {s : Set A} {c y : A → K}
    (hc : LiftsOn c s) (hy : LiftsOn y s) (hc' : ∀ z ∈ s, Price 0 (c z)) :
    LiftsOn (fun z => back r a f (c z) (y z)) s := by
  have ly : LiftsOn (fun z => y z / a) s := by
    simp only [div_eq_mul_inv]; exact hy.mul (.const _)
  have lc : LiftsOn (fun z => c z / a) s := by
    simp only [div_eq_mul_inv]; exact hc.mul (.const _)
  refine BasinZ.lifts_fixedZ (fun z hz => h.basin (hc' _ hz) _) ly ?_
  exact (ly.comp LiftsOn.id.fst (fun _ h => h.1)).sub
    ((lc.comp LiftsOn.id.fst (fun _ h => h.1)).mul
      (h.lift.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)))

end Good
end Pad

/-! ## A run, with a choice of rotation rate adjustment -/

section
variable [Request] [Design] [Block] [Loom] [Tidy]

structure Shuttle where
  k : ℝ
  P : Plan
  σ : Speed
  p : WallTen
  q : Pilot
  b : Baton
  a : Act
  reader : Kiosk.Reader
  offset : K
  tiny : Price (5 * life) offset
  /-- Neck rim. We can tune this depending on how cheap an inner
  estimate we want, versus how far we need it to hold. -/
  rim : ℝ
  deep : 100 * (k + (c 132 : ℝ) * haze) ≤ rim
  top : rim ≤ (s 490 : ℝ)
  base : Enabled q k P σ p none 0
  run : Cast q k P (regular P.s σ p) b a
  inside : Kiosk.Inside ⟨q, reader, none⟩ σ b.Q a.sound
  clean : Kin.SameB ftn (Kin.clean q σ.ν ftn b.Q a.sound.1 a.sound.2) 0

namespace Shuttle
variable (R : Shuttle)

abbrev w := R.q.width
abbrev g₀ := regular R.P.s R.σ R.p
abbrev ℓ := lapse R.g₀
abbrev ω := R.b.omega
abbrev Q := R.b.Q
abbrev range := spanRange R.q R.k R.P R.Q
abbrev α := R.a.alpha
abbrev sound := R.a.sound.1
abbrev knob := R.a.sound.2

def fee := margin (3 * R.rim)

theorem valid : R.P.Valid R.k := R.base.valid

theorem worthy : R.q.Worthy := R.base.worthy

theorem picture : Picture R.q R.range 13 R.g₀ R.b R.a := R.run.picture

theorem size :
    1000 ≤ R.k ∧
    1000 ≤ R.w ∧
    100 * (R.k + R.w) ≤ R.rim ∧
    1000000 * R.rim ≤ R.fee ∧
    100000000 * R.fee ≤ lumen ∧
    100000000 * lumen ≤ life := by
  unfold fee
  price [R.deep, R.top, R.valid.lower, R.worthy.width_lo, R.worthy.width_hi]

theorem bands : Bands R.q (3 * R.rim) R.g₀ R.b R.a :=
  R.picture.bands _ ⟨by
    change 10 * (R.k + _) ≤ _
    price [R.deep, R.valid.lower], by price [R.top]⟩

scoped macro "fare" : tactic =>
  let r := Lean.mkIdent `R
  `(tactic| rarith [size $r])

theorem kpos : 0 < R.k := by fare

theorem rpos : 0 < R.rim := by fare

theorem wpos : 0 < R.w := by fare

/-- Our macro time rate and turn rate read off from the screen.
The fields of `Knob` after the shape are these two rates (the latter
in inner units). -/
def tick (t : K) := (R.knob (t/ftn)).2.1
def turn (t : K) := (R.knob (t/ftn)).2.2 / ftn

/-- Slopes for going from lab to body. -/
def lam : K := R.ℓ + Bell.mean (fun t => R.tick t - R.ℓ)
def yaw : K := R.ω + Bell.mean (fun t => R.turn t - R.ω) + R.offset

/-- Oscillations for going from lab to body. -/
def bob : K → K := Bell.part (fun t => R.tick t - R.ℓ)
def roll : K → K := Bell.part (fun t => R.turn t - R.ω)

/-- Clock, turn angle and inverse clock. The taper parameter will be
one in the near-body region and zero far away. -/
def clock (c t : K) := R.lam * t + c * R.bob t
def angle (c t : K) := R.yaw * t + c * R.roll t
def lab (c t : K) := Pad.back (2*R.k) R.lam R.bob c t

theorem speed : Price (9*lumen/10) R.σ := R.base.speed.mono (by price [])

theorem omega : Price (9*lumen/10) R.ω := R.run.scale.price.mono (by price [])

theorem price_alpha (t : K) : Price (life - lumen - R.fee) (R.α t) :=
  R.bands.tilt t

theorem knob_shape (T : K) (n : KS2) :
    Price (2*life - R.fee) ((R.knob T).1 n) := by
  have h : Price (2*life - R.fee) ((R.knob T).1 n - 0) := (R.bands.knob T n).fst
  rwa [sub_zero] at h

theorem tick_gap (t : K) :
    Price (2*life - R.fee) (R.tick t - R.b.lapse t) := by
  have h : Price (2*life - R.fee) (R.tick t - R.b.lapse (ftn * (t/ftn))) :=
    (R.bands.knob (t/ftn) (KSph.toSph 0)).snd.fst
  rwa [mul_div_cancel₀ _ (mon_pos _).ne'] at h

theorem tick_dif (t : K) : Price (life - R.fee) (R.tick t - R.ℓ) :=
  ((R.tick_gap t).mono (by fare)).sub_trans (R.bands.lap t)

theorem turn_dif (t : K) : Price (life - R.fee) (R.turn t - R.ω) := by
  have h : Price (2*life - R.fee) ((R.knob (t/ftn)).2.2 - ftn * R.ω) :=
    (R.bands.knob (t/ftn) (KSph.toSph 0)).snd.snd
  rw [turn, div_sub' (mon_pos _).ne']
  exact (h.div (ExactPrice.mon _).low).mono (by rarith)

variable [TidyTheory]

theorem fill : RegularFill R.k (lumen/2 - PredMeter) R.P R.σ R.p R.g₀ :=
  TidyTheory.fill R.base.toBaseDoor.openDoor

theorem response : RegularResponse R.k R.g₀ :=
  TidyTheory.response R.base.toBaseDoor

theorem lapse_dif : Price (9*lumen/10) (R.ℓ - 1) :=
  R.response.lapse_diff.mono (by price [R.base.ceiling])

theorem lapse_price : ExactPrice 0 R.ℓ := exact_one (R.lapse_dif.high (by fare))

theorem tick_one (t : K) : High 0 (R.tick t - 1) :=
  ((R.tick_dif t).high (by fare)).sub_trans (R.lapse_dif.high (by fare))

theorem tick_price (t : K) : ExactPrice 0 (R.tick t) := exact_one (R.tick_one t)

-- Internal estimates throughout with TidyTheory.

set_option linter.unusedSectionVars false

theorem tick_bell :
    Bell R.P (life - R.fee) (fun t => R.tick t - R.ℓ) :=
  (((R.picture.knows.bell (KSph.toSph 0)).snd.fst).sub
    (.const R.lapse_price.price)).reprice R.tick_dif

theorem turn_bell :
    Bell R.P (life - R.fee) (fun t => R.turn t - R.ω) := by
  have b : Bell R.P (0 + -life) R.turn := by
    rw [show R.turn = fun t => (R.knob (t/ftn)).2.2 * ftn⁻¹ from
      funext fun _ => div_eq_mul_inv ..]
    exact (R.picture.knows.bell (KSph.toSph 0)).snd.snd.mul
      (.const (ExactPrice.mon life).low.inv)
  exact (b.sub (.const (R.omega.mono (by fare)))).reprice R.turn_dif

variable [BellTheory]

theorem bob_bell : Bell R.P (life - R.fee) R.bob :=
  R.tick_bell.bell_part R.valid

theorem roll_bell : Bell R.P (life - R.fee) R.roll :=
  R.turn_bell.bell_part R.valid

theorem lam_dif : Price (life - R.fee) (R.lam - R.ℓ) := by
  rw [lam, add_sub_cancel_left]
  exact R.tick_bell.price_mean R.valid

theorem yaw_dif : Price (life - R.fee) (R.yaw - R.ω) := by
  rw [yaw, add_assoc, add_sub_cancel_left]
  exact (R.turn_bell.price_mean R.valid).add (R.tiny.mono (by fare))

theorem lam_one : Price (9*lumen/10) (R.lam - 1) :=
  (R.lam_dif.mono (by fare)).sub_trans R.lapse_dif

theorem lam_price : ExactPrice 0 R.lam := exact_one (R.lam_one.high (by fare))

theorem yaw_price : Price (9*lumen/10) R.yaw :=
  recover (R.yaw_dif.mono (by fare)) R.omega

theorem alpha_hol (t : K) : Hol R.α (disc (2*R.k) t) :=
  (R.picture.tilt.regularZ R.valid).hol _ (Set.mem_univ _)

theorem bob_hol (t : K) : Hol R.bob (disc (2*R.k) t) :=
  (R.bob_bell.regularZ R.valid).hol _ (Set.mem_univ _)

theorem roll_hol (t : K) : Hol R.roll (disc (2*R.k) t) :=
  (R.roll_bell.regularZ R.valid).hol _ (Set.mem_univ _)

theorem bob_good : Pad.Good R.lam R.bob (2*R.k) (life - R.fee) :=
  ⟨R.lam_price, by fare, R.bob_bell.price, R.bob_hol, R.bob_bell.lifts⟩

theorem clock_period (c t j : K) (hj : IntK j) :
    R.clock c (t + K.pi*j) = R.clock c t + R.lam * (K.pi*j) := by
  rw [clock, clock, R.bob_bell.period t j hj, mul_add, add_right_comm]

theorem angle_period (c t j : K) (hj : IntK j) :
    R.angle c (t + K.pi*j) = R.angle c t + R.yaw * (K.pi*j) := by
  rw [angle, angle, R.roll_bell.period t j hj, mul_add, add_right_comm]

theorem angle_err {c : K} (hc : Price 0 c) (t) :
    Price (life - R.fee) (R.angle c t - R.yaw*t) := by
  rw [angle, add_sub_cancel_left]
  exact pmulr hc (R.roll_bell.price t)

theorem clock_err {c : K} (hc : Price 0 c) (t) :
    Price (life - R.fee) (R.clock c t - R.lam*t) := by
  rw [clock, add_sub_cancel_left]
  exact pmulr hc (R.bob_bell.price t)

theorem clock_hol (c t : K) : Hol (R.clock c) (disc (2*R.k) t) :=
  ((Hol.const _).mul .id).add ((Hol.const _).mul (R.bob_hol t))

theorem angle_hol (c t : K) : Hol (R.angle c) (disc (2*R.k) t) :=
  ((Hol.const _).mul .id).add ((Hol.const _).mul (R.roll_hol t))

variable [ArcTheory]

theorem clock_lab {c : K} (hc : Price 0 c) (s) : R.clock c (R.lab c s) = s :=
  R.bob_good.fw hc s

theorem lab_clock {c : K} (hc : Price 0 c) (t) : R.lab c (R.clock c t) = t :=
  R.bob_good.bw hc t

theorem lab_err {c : K} (hc : Price 0 c) (s) :
    Price (life - R.fee) (R.lab c s - s / R.lam) :=
  R.bob_good.err hc s

theorem lab_period {c : K} (hc : Price 0 c) (s j : K) (hj : IntK j) :
    R.lab c (s + R.lam * (K.pi*j)) = R.lab c s + K.pi*j := by
  conv => lhs; rw [← R.clock_lab hc s]
  rw [← R.clock_period _ _ _ hj, R.lab_clock hc]

theorem lab_move {c d u v : K} (hc : Price 0 c) (hd : Price 0 d)
    {p : ℝ} (hp : p < life - R.fee) (h : High p (u-v)) :
    High p (R.lab c u - R.lab d v) := by
  refine ((R.lab_err hc u).high hp).sub_trans (.sub_trans ?_ ((R.lab_err hd v).high hp).sub_symm)
  rw [← sub_div]
  exact (h.div R.lam_price.low).mono (sub_zero p).ge

theorem lab_mem {c d u v : K} (hc : Price 0 c) (hd : Price 0 d)
    (h : u ∈ disc (2*R.k) v) :
    R.lab c u ∈ disc (2*R.k) (R.lab d v) :=
  R.lab_move hc hd (by fare) h

theorem lab_hol {c : K} (hc : Price 0 c) (s) :
    Hol (R.lab c) (disc (2*R.k) s) :=
  fun _ h => R.bob_good.arc (.const _) h (fun _ _ => hc)

theorem lab_lifts [GenericTheory] : Lifts (R.lab 1) :=
  R.bob_good.lifts (.const _) .id fun _ _ => .one

theorem angle_lifts : Lifts (R.angle 1) :=
  ((LiftsOn.const _).mul .id).add ((LiftsOn.const _).mul R.roll_bell.lifts)

theorem lab_at (s) : HolAt (R.lab 1) s := ⟨_, R.lab_hol .one s⟩

theorem angle_at (t) : HolAt (R.angle 1) t := ⟨_, R.angle_hol _ t⟩

theorem clock_at (t) : HolAt (R.clock 1) t := ⟨_, R.clock_hol _ t⟩

theorem dif_clock (t v) : difZ (R.clock 1) t v = v * R.tick t := by
  rw [(R.clock_at t).difZ_eq_smul, smul_eq_mul]
  have h : HolAt R.bob t := ⟨_, R.bob_hol t⟩
  have e : difZ (R.clock 1) t 1 = R.lam • 1 + (1 : K) • difZ R.bob t 1 :=
    ((HasDifZ.id.const_smul _).add ((h.hasDifZ 1).const_smul _)).difZ
  rw [e, bob, R.tick_bell.dif_part R.valid, lam, one_smul, smul_eq_mul]
  ring

theorem dif_angle (t v) : difZ (R.angle 1) t v = v * (R.turn t + R.offset) := by
  rw [(R.angle_at t).difZ_eq_smul, smul_eq_mul]
  have h : HolAt R.roll t := ⟨_, R.roll_hol t⟩
  have e : difZ (R.angle 1) t 1 = R.yaw • 1 + (1 : K) • difZ R.roll t 1 :=
    ((HasDifZ.id.const_smul _).add ((h.hasDifZ 1).const_smul _)).difZ
  rw [e, roll, R.turn_bell.dif_part R.valid, yaw, one_smul, smul_eq_mul]
  ring

theorem dif_lab (s v) : difZ (R.lab 1) s v = v / R.tick (R.lab 1 s) := by
  rw [eq_div_iff (R.tick_price _).ne_zero, ← R.dif_clock]
  have h := (R.clock_at _).hasDifZ_comp ((R.lab_at s).hasDifZ v)
  simp only [R.clock_lab Price.one] at h
  exact h.uniq HasDifZ.id

theorem lab_price_sub {s t : K} (hst : s ∈ disc (2*R.k) t)
    {p : ℝ} (h : Price p (s-t)) :
    Price p (R.lab 1 s - R.lab 1 t) := by
  rw [← zero_add p]
  exact (R.lab_hol .one t).price_sub_of_difZ
    (fun z _ _ hv => by rw [R.dif_lab]; exact pdivl hv (R.tick_price _).low)
    hst mem_disc_self h

theorem omega_sharp : Price (lumen - R.fee) R.ω :=
  R.run.scale.price.mono (by
    have h : Bb + Jj ≤ R.w := by price [R.worthy.width_lo]
    rarith [h, R.size])

theorem price_dif_alpha (t) : Price (life - 2*R.fee) (difZ R.α t 1) := by
  have h : Price (life - lumen - R.fee) ![-R.α t 1, R.α t 0] := by
    intro i
    fin_cases i
    · exact (R.price_alpha t 1).neg
    · exact R.price_alpha t 0
  have h' : Price (life - R.fee) (leadRate R.b R.α t) := R.bands.rate t
  unfold leadRate at h'
  rw [← add_sub_cancel_right (difZ R.α t 1) (R.b.omega • ![-R.α t 1, R.α t 0])]
  exact (h'.mono (by fare)).sub
    ((R.omega_sharp.smul h).mono (by rarith))

theorem alpha_price_sub {s t : K} (hst : s ∈ disc (2*R.k) t)
    {p : ℝ} (h : Price p (s-t)) :
    Price (life - 2*R.fee + p) (R.α s - R.α t) := by
  apply (R.alpha_hol t).price_sub_of_difZ _ hst mem_disc_self h
  intro z hz v hv
  rw [((R.alpha_hol t).at_disc hz).difZ_eq_smul]
  exact psmulr hv (R.price_dif_alpha z)

theorem angle_short {s t : K} (hst : s ∈ disc (2*R.k) t)
    {p : ℝ} (h : Price p (s-t)) :
    Price (life - R.fee + p) (R.angle 1 s - R.angle 1 t - R.ω * (s-t)) := by
  rw [mul_sub, sub_sub_sub_comm]
  refine ((R.angle_hol 1 t).sub ((Hol.const R.ω).mul .id)).price_sub_of_difZ
    (fun z _ v hv => ?_) hst mem_disc_self h
  have e : difZ (fun u => R.angle 1 u - R.ω * u) z v =
      difZ (R.angle 1) z v - R.ω * v :=
    (((R.angle_at z).hasDifZ v).sub (HasDifZ.id.const_smul _)).difZ
  rw [e, R.dif_angle, mul_comm R.ω, ← mul_sub, add_sub_right_comm]
  exact pmulr hv ((R.turn_dif z).add (R.tiny.mono (by fare)))

theorem angle_change {s t c d : K} (hc : Price 0 c) (hd : Price 0 d) (h : Price 0 (s-t)) :
    Price (life - R.fee) (R.angle c s - R.angle d t - R.ω * (s-t)) := by
  rw [show R.angle c s - R.angle d t - R.ω * (s-t) =
    (R.angle c s - R.yaw*s) - (R.angle d t - R.yaw*t) + (R.yaw - R.ω)*(s-t) by ring]
  exact ((R.angle_err hc s).sub (R.angle_err hd t)).add (pmull R.yaw_dif h)

theorem angle_sub {s t c d : K} (hc : Price 0 c) (hd : Price 0 d) (h : Price 0 (s-t)) :
    Price (9*lumen/10) (R.angle c s - R.angle d t) :=
  recover ((R.angle_change hc hd h).mono (by fare)) (pmull R.omega h)

theorem lab_change {s t c d : K} (hc : Price 0 c) (hd : Price 0 d) (h : Price 0 (s-t)) :
    Price (life - R.fee) (R.lab c s - R.lab d t - (s-t)/R.ℓ) := by
  rw [show R.lab c s - R.lab d t - (s-t)/R.ℓ =
    (R.lab c s - s/R.lam) - (R.lab d t - t/R.lam) - (R.lam-R.ℓ)*(s-t)/R.lam/R.ℓ by
      have := R.lapse_price.ne_zero
      have := R.lam_price.ne_zero
      field_simp
      ring]
  exact ((R.lab_err hc s).sub (R.lab_err hd t)).sub
    (pdivl (pdivl (pmull R.lam_dif h) R.lam_price.low) R.lapse_price.low)

end Shuttle
end

/-! ## Radius calibration

The body coordinates must use the exact pilot radius up to and a bit
past the screen (we don't want an additional coordinate correction
in the boundary conditions). But the core problem uses stereographic
radius, whereas the observation of the exterior geometry will use
exponential radius. Here is one very local reconciliation. It
produces some second-order terms in the wave metric in the transition
region; these are harmless since the gauge there can still be changed.
-/

namespace Radius

variable [Request] [Design] [Block]

def shift (x : K) :=
  K.smoothTransition (36 - (x/ftn)^2) * (2*K.arctan (x/2) - x)

/-- From body radius to exponential radius. -/
def bend (x : K) := x + shift x

/-- From exponential radius to body radius. -/
def unbend (x : K) := Pad.back life 1 shift 1 x

/-- From exponential radius to (twice) stereographic radius. -/
def stere (x : K) := 2*(K.sin (x/2) / K.cos (x/2))

def rho (x : K) := stere (bend x)

variable {x y : K} {p : ℝ}

theorem at_zero : bend 0 = 0 := by simp [bend, shift]

theorem near (hx : |x/ftn| ≤ 5) : bend x = 2*K.arctan (x/2) := by
  have hs : (x/ftn)^2 ≤ (5:K)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h : 1 ≤ 36 - (x/ftn)^2 := le_sub_comm.mp (hs.trans (by norm_num))
  rw [bend, shift, K.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

theorem far_shift (hx : 6 ≤ |x/ftn|) : shift x = 0 := by
  have h : 36 - (x/ftn)^2 ≤ 0 := by
    apply sub_nonpos.mpr
    rw [show (36:K) = 6^2 by norm_num]
    exact sq_le_sq.mpr (by simpa only [abs_of_pos (by norm_num : (0 : K) < 6)])
  rw [shift, K.smoothTransition.zero_of_nonpos h, zero_mul]

theorem far (hx : 6 ≤ |x/ftn|) : bend x = x := by rw [bend, far_shift hx, add_zero]

theorem six_price (hx : |x/ftn| ≤ 6) : Price life x := by
  rw [← div_mul_cancel₀ x (mon_pos _).ne']
  exact pmulr ((Price.ofNat 6).of_abs_le (hx.trans (le_abs_self _))) (Price.mon life)

theorem low_shift (hx : ¬Price life x) : shift x = 0 :=
  far_shift (le_of_not_ge (fun h => hx (six_price h)))

theorem shift_price (hx : Price p x) : Price (3*p) (shift x) :=
  pmulr (Price.smoothTransition _) (atan_price hx)

theorem cost (x : K) : Price (3*life) (shift x) := by
  by_cases h : Price life x
  · exact shift_price h
  · rw [low_shift h]
    exact .zero

theorem err (hx : Price p x) : Price (3*p) (bend x - x) := by
  rw [bend, add_sub_cancel_left]; exact shift_price hx

theorem lift : Lifts shift := by
  unfold shift
  simp only [div_eq_mul_inv]
  exact ((LiftsOn.const _).sub ((LiftsOn.id.mul (.const _)).pow 2)).smoothTransition.mul
    (((LiftsOn.const _).mul (LiftsOn.id.mul (.const _)).arctan).sub .id)

theorem lifts : Lifts bend := LiftsOn.id.add lift

variable [ArcTheory] [ElemTheory]

theorem shift_hol (x : K) : Hol shift (disc life x) := by
  intro f hf h
  by_cases hx : Price life x
  · have h₁ z (hz : z ∈ delta) : Price life (f z) :=
      recover (High.price (h hz)) hx
    have h₂ z (hz : z ∈ delta) : Price 0 (36 - (f z/ftn)^2) := by
      refine (Price.ofNat _).sub ?_
      exact (((h₁ z hz).div (ExactPrice.mon _).low).pow _).mono (by rarith)
    have h₃ z (hz : z ∈ delta) : Price 0 (f z/2) :=
      (pdivl (h₁ z hz) two.low).mono (by price [])
    exact (((Arc.const _).sub ((arc_div hf _).pow _)).smoothTransition
      (fun z hz => (h₂ z hz).sub (h₂ _ zero_mem_delta))).mul
      (((Arc.const _).mul ((arc_div hf _).arctan
        (fun z hz => (h₃ z hz).sub (h₃ _ zero_mem_delta)))).sub hf)
  · refine (Arc.const 0).congr fun z hz => (low_shift ?_).symm
    exact fun h' => hx (recover (High.price (h hz)).sub_symm h')

theorem good : Pad.Good 1 shift life (3*life) :=
  ⟨.one, by price [], cost, shift_hol, lift⟩

theorem hol_life (x : K) : Hol bend (disc life x) := Hol.id.add (shift_hol _)

theorem hol (hx : ExactPrice p x) : Hol bend (disc p x) := by
  rcases le_or_gt life p with hp | hp
  · exact (hol_life x).mono (fun _ h => High.mono h hp)
  · intro f hf h
    refine hf.congr fun z hz => ?_
    have h' : ExactPrice p (f z) := add_sub_cancel x (f z) ▸ hx.add (h hz)
    rw [bend, low_shift (fun h => hp.not_ge (h.le h'.low)), add_zero]

theorem unbend_bend (x : K) : unbend (bend x) = x := by
  simpa only [unbend, bend, one_mul] using good.bw Price.one x

theorem bend_unbend (x : K) : bend (unbend x) = x := by
  simpa only [unbend, bend, one_mul] using good.fw Price.one x

theorem unbend_cost (x : K) : Price (3*life) (unbend x - x) := by
  simpa only [unbend, div_one] using good.err Price.one x

theorem unbend_far (hx : 6 ≤ |x/ftn|) : unbend x = x := by
  simpa only [far hx] using unbend_bend x

theorem unbend_lifts [GenericTheory] : Lifts unbend :=
  good.lifts (.const _) .id fun _ _ => .one

theorem unbend_hol_life (x : K) : Hol unbend (disc life x) :=
  fun _ h => good.arc (.const _) h (fun _ _ => .one)

theorem unbend_hol (hx : ExactPrice p x) : Hol unbend (disc p x) := by
  rcases le_or_gt life p with hp | hp
  · exact (unbend_hol_life x).mono (fun _ h => High.mono h hp)
  · intro f hf h
    refine hf.congr fun z hz => (unbend_far ?_).symm
    have h' : ExactPrice p (f z) := add_sub_cancel x (f z) ▸ hx.add (h hz)
    exact le_of_not_ge (fun hh => hp.not_ge ((six_price hh).le h'.low))

theorem small_sub (h : Price p (x-y)) : High p (shift x - shift y) := by
  rcases le_or_gt p life with hp | hp
  · exact ((cost x).sub (cost y)).high (by price [hp])
  exact ((shift_hol y).price_sub_disc (fun _ _ => cost _) (h.high hp) mem_disc_self h).high
    (by price [])

theorem bend_sub (h : Price p (x-y)) : Price p (bend x - bend y) := by
  rw [bend, bend, add_sub_add_comm]
  exact h.add (small_sub h).price

theorem exact_sub (h : ExactPrice p (x-y)) : ExactPrice p (bend x - bend y) := by
  rw [bend, bend, add_sub_add_comm]
  exact h.add (small_sub h.price)

theorem bend_price (h : Price p x) : Price p (bend x) := by
  rw [← sub_zero (bend x), ← at_zero]; exact bend_sub (by rwa [sub_zero])

theorem bend_exact (h : ExactPrice p x) : ExactPrice p (bend x) := by
  rw [← sub_zero (bend x), ← at_zero]; exact exact_sub (by rwa [sub_zero])

theorem mono : StrictMono bend := by
  intro x y h
  obtain ⟨p, hp⟩ := exists_exact (sub_pos.mpr h).ne'
  have hs := (small_sub hp.price).sub_symm.abs_lt hp.low
  rw [abs_of_pos (sub_pos.mpr h)] at hs
  unfold bend
  linarith only [(abs_lt.mp hs).2]

theorem pos (h : 0 < x) : 0 < bend x := at_zero ▸ mono h

theorem unbend_sub (h : Price p (x-y)) : Price p (unbend x - unbend y) := by
  by_cases hz : unbend x - unbend y = 0
  · rw [hz]; exact .zero
  obtain ⟨q, hq⟩ := exists_exact hz
  have h' := exact_sub hq
  rw [bend_unbend, bend_unbend] at h'
  exact hq.price.mono (h.le h'.low)

theorem unbend_exact (h : ExactPrice p x) : ExactPrice p (unbend x) := by
  refine ⟨?_, ?_⟩
  · rw [← sub_zero (unbend x), show 0 = unbend 0 by simpa only [at_zero] using
      (unbend_bend 0).symm]
    exact unbend_sub (by rw [sub_zero]; exact h.price)
  · rintro ⟨q,hq,h'⟩
    have h'' := bend_price h'
    rw [bend_unbend] at h''
    exact hq.not_ge (h''.le h.low)

/-! ### The stereographic radius in the overlap -/

omit [ArcTheory] [ElemTheory] in
theorem stere_eq : stere (2*K.arctan (x/2)) = x := by
  rw [stere, mul_div_cancel_left₀ _ two_ne_zero, K.tan_arctan, mul_div_cancel₀ _ two_ne_zero]

omit [ArcTheory] [ElemTheory] in
theorem rho_near (hx : |x/ftn| ≤ 5) : rho x = x := by rw [rho, near hx, stere_eq]

omit [ArcTheory] [ElemTheory] in
theorem down_stere (h : High 0 x) : 2*K.arctan (stere x / 2) = x := by
  rw [stere, mul_div_cancel_left₀ _ two_ne_zero, K.arctan_tan, mul_div_cancel₀ _ two_ne_zero]
  rw [abs_div, abs_of_pos (zero_lt_two' K)]
  exact div_lt_div_of_pos_right ((abs_of_pos K.pi_pos) ▸ h.abs_lt (by zprice [])) zero_lt_two

theorem high_bend (h : High 0 x) : High 0 (bend x) :=
  let ⟨_, hp, h'⟩ := h
  (bend_price h').high hp

theorem down_rho (h : High 0 x) : 2*K.arctan (rho x / 2) = bend x :=
  down_stere (high_bend h)

theorem pos_rho (h : High 0 x) (hpos : 0 < x) : 0 < rho x := by
  have g := pos hpos
  rw [← down_rho h] at g
  have hx := K.arctan_pos.mp (pos_of_mul_pos_right g zero_le_two)
  linarith only [hx]

omit [ArcTheory] [ElemTheory] in
theorem den (h : High 0 x) : ExactPrice 0 (K.cos (x/2)) := by
  obtain ⟨q, hq, h'⟩ := h
  exact exact_one ((cos_price (pdivl h' two.low)).high (by rarith [hq]))

omit [ArcTheory] [ElemTheory] in
theorem stere_price (h : High 0 x) (hx : Price p x) : Price p (stere x) :=
  pmulr two.price (pdivl ((pdivl hx two.low).of_abs_le (K.abs_sin_le_abs _)) (den h).low)

theorem rho_price (h : High 0 x) (hx : Price p x) : Price p (rho x) :=
  stere_price (high_bend h) (bend_price hx)

theorem rho_err (h : High 0 x) (hx : Price p x) : Price (3*p) (rho x - x) := by
  have e := atan_price (rho_price h hx)
  rw [down_rho h] at e
  exact e.sub_symm.sub_trans (err hx)

theorem rho_exact (h : High 0 x) (hx : ExactPrice p x) : ExactPrice p (rho x) :=
  add_sub_cancel x (rho x) ▸ hx.add ((rho_err h hx.price).high (by rarith [h.lt hx.low]))

theorem hol_stere : Hol stere delta := by
  intro f hf h
  have hf' z (hz : z ∈ delta) := pdivl (High.price (h hz)) two.low
  have wd z hz := (hf' z hz).sub (hf' _ zero_mem_delta)
  exact (Arc.const _).mul (((arc_div hf _).sin wd).div ((arc_div hf _).cos wd)
    (fun _ _ => Price.cos _) (den (h zero_mem_delta)).low)

theorem hol_rho (h : High 0 x) (hx : ExactPrice p x) : Hol rho (disc p x) := by
  intro f hf hm
  apply hol_stere (hol hx hf hm)
  intro z hz
  apply high_bend
  have hv : High 0 (f z - x) := High.mono (hm hz) (h.lt hx.low).le
  exact sub_add_cancel (f z) x ▸ hv.add h

theorem rho_high_sub (h : High 0 x) (hx : ExactPrice p x) (h' : High p (y-x)) :
    High p (rho y - rho x) := by
  obtain ⟨_,hq,hq'⟩ := h'
  have hy : Price p y := recover (hq'.mono hq.le) hx.price
  have hp := h.lt hx.low
  exact ((rho_err (hy.high hp) hy).high (by rarith [hp])).sub_trans
    (High.sub_trans (hq'.high hq) ((rho_err h hx.price).high (by rarith [hp])).sub_symm)

theorem lift_rho : LiftsOn rho delta := by
  have l : LiftsOn (fun x => bend x / 2) delta :=
    (lifts.mono (Set.subset_univ _)).div (.const _) (fun _ _ => two_ne_zero)
  exact (LiftsOn.const _).mul (l.sin.div l.cos fun _ hx => (den (high_bend hx)).ne_zero)

end Radius

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
