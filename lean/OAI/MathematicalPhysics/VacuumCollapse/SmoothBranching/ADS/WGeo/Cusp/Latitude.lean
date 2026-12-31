module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Moment

/-! # Optical readings on radial probes I: latitude algebra

ADS hgeo. Radial probes, also allowing small shifts in two directions:
along the ray and vertically. Work mainly on the northern hemisphere.
Calculate

* the readings on the classical central source;
* an affine cancellation on arbitrary sources;
* the coefficients and quadrature controlling the crease, at an equatorial
  probe.

Dial the parameters to either the flat optical reading or the through term
(no shifts in the latter case). For both, we get results at the end of
`Show.Reply`:

* `leading` (including wider aperture);
* `affine`: outside the equatorial crease, an **exact** interpolation law,
  not just a smooth asymptotic;
* `exterior`: change in reading due to small shifts, to second order;
* `interior`: on the crease, simultaneous variation of height and shifts,
  via the swept absolute value. `scaled` is the height-only law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc
open scoped ComplexConjugate

/-- Algebra after pricing. -/
theorem via {A : Type} [Prices A] {r : ℝ} {x y : A} (h : Price r x) (e : y = x) :
    Price r y := e.symm ▸ h

variable [Zoom]

/-! ## Ray and height -/

structure Ray (s : K) (z : Sp) : Prop where
  plus : (modes z).1.normSq = 1+s
  minus : (modes z).2.normSq = 1-s

namespace Ray

variable {s : K} {z : Sp} (hz : Ray s z)
include hz

theorem range : |s| ≤ 1 := by
  have a := KC.normSq_nonneg (modes z).1
  have b := KC.normSq_nonneg (modes z).2
  rw [hz.plus] at a
  rw [hz.minus] at b
  exact abs_le.mpr ⟨by karith [a], sub_nonneg.mp b⟩

theorem energy : erg z = 1 := by
  have e := total_modes z
  rw [total, hz.plus, hz.minus] at e
  karith [e]

theorem exact : ExactPrice 0 z := by
  constructor
  · rw [← price_erg, hz.energy, mul_zero]
    exact .one
  · rw [← low_erg, hz.energy, mul_zero]
    zprice []

end Ray

def up : Fin 3 → K := arr3 0 0 1

theorem dot_up (v : Fin 3 → K) : up ⬝ᵥ v = v 2 := by
  simp only [up, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2, zero_mul, one_mul, zero_add]

def poleMap (z : Sp) := spSigma up z

theorem poleMap_eq (z : Sp) :
    poleMap z = arr4 (z 3) (-z 2) (-z 1) (z 0) := by
  rw [poleMap, spSigma, psigma_eq]
  apply Beacon.ext4
  all_goals sp_cut [KSpin.asReal, KSpin.asSpin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, KSpin.mat2, Matrix.of_apply, up, arr3_0, arr3_1, arr3_2, neg_mul, neg_neg, zero_sub]

theorem modes_pole (z : Sp) :
    modes (poleMap z) = ((modes z).1, -(modes z).2) := by
  sp_cut [poleMap_eq, modes_eq] <;> karith

theorem ray_of_erg {z : Sp} (hz : erg z = 1) : Ray ((Pack.dir z).1 2) z := by
  have v : z ⬝ᵥ poleMap z = 2 * defect (modes z) := by
    sp_cut [dotProduct, Fin.sum_univ_four, poleMap_eq, defect, modes_eq]
    karith
  rw [poleMap, spSigma_quad, hz, dot_up, defect] at v
  have t := total_modes z
  rw [hz, total] at t
  constructor <;> karith [v,t]

/-- Our convenient representative. -/
def rod (s : K) : Sp :=
  arr4 (K.sqrt (1+s)+K.sqrt (1-s)) 0 0 (K.sqrt (1+s)-K.sqrt (1-s))

theorem rod_modes (s : K) :
    modes (rod s) = (↑(K.sqrt (1+s)), ↑(K.sqrt (1-s))) := by
  sp_cut [rod, modes_eq] <;> karith

theorem rod_ray {s : K} (h : |s| ≤ 1) : Ray s (rod s) := by
  constructor
  · rw [rod_modes]
    sp_cut [zero_sub]
    rw [K.sq_sqrt (by karith [(abs_le.mp h).1])]
    ring
  · rw [rod_modes]
    sp_cut [zero_sub]
    rw [K.sq_sqrt (sub_nonneg.mpr (abs_le.mp h).2)]
    ring

variable {r : ℝ}

theorem rod_step {s : K} (h : |s| ≤ 1) (hs : Price r s) :
    Price r (rod s - rod 0) := by
  have d (x : K) (hx : 0 ≤ x) (he : Price r (x-1)) :
      Price r ((K.sqrt x : KC)-1) := by
    have e : Price r ((K.sqrt x - 1)*(K.sqrt x + 1)) := by
      rw [mul_comm, ← sq_sub_sq, K.sq_sqrt hx, one_pow]; exact he
    rw [← KC.ofK_one, ← KC.ofK_sub]
    zprice +sign [e, K.sqrt_nonneg x]
  rw [← price_modes, modes_sub, rod_modes, rod_modes, add_zero, sub_zero, K.sqrt_one, KC.ofK_one]
  exact Price.pair (d _ (by karith [(abs_le.mp h).1]) (by rwa [add_sub_cancel_left]))
    (d _ (sub_nonneg.mpr (abs_le.mp h).2) (by rw [sub_right_comm, sub_self, zero_sub]; exact hs.neg))

/-! ## The radial dial -/

structure Dial extends Beacon where
  α : K
  back : K
  mark : K

namespace Dial

open Beacon

variable (p : Dial)

def u : K := p.α*p.τ - p.back
def v : K := p.α*p.β
def N : K := p.u^2 + p.v^2

structure Ready (ℓ : K) : Prop extends p.Valid ℓ where
  dim : Price 0 p.α
  back : Price 0 p.back
  price : Price 0 p.mark
  low : Low 0 p.N

/-- Probe: position spinor plus second component with offsets d radial and vertical. -/
def send (z : Sp) (d : K × K) : Zond :=
  (z, (1/2:K) • ((p.back + d.1) • z + d.2 • poleMap z))

def red (z : Sp) (d : K × K) : Toss := flash p.mark (p.send z d)
def blue (z : Sp) (d : K × K) : Toss := p.echo p.α (p.send z d)

/-- North and south complex offsets. -/
def north (d : K × K) := p.u - (d.1+d.2)
def south (d : K × K) := p.u - (d.1-d.2)
def eyes (d : K × K) : Modes :=
  (KC.mk (p.north d / 2) (-p.v/2), KC.mk (p.south d / 2) (p.v/2))

def redCore : Form := (0, (KC.I,-KC.I))
def blueCore (d : K × K) : Form := ((p.α,p.α), p.eyes d)

def flex (m : Modes) (b : Form) : Form := (m*b.1, m*b.2)

theorem red_det (z : Sp) : det z = flex (modes z).swap redCore := by
  rw [redCore, flex, mul_zero, mul_comm]
  rfl

theorem blue_tw (z : Sp) (d : K × K) :
    p.tw (target p.α (p.send z d)) = flex (bar (modes z)) (p.blueCore d) := by
  simp only [target, send, tw, modes_smul, modes_add, modes_pole]
  sp_cut [flex, blueCore, eyes, north, south, bar, u, v, color] <;> karith

theorem blue_form (z : Sp) (d : K × K) :
    (p.blue z d).2.2 = flex (bar (modes z)) (p.blueCore d) := p.blue_tw ..

theorem sound_flex (m : Modes) (b : Form) (W : Zond) :
    p.sound (flex m b) W = m * p.sound b W := by
  simp only [sound, flex, mul_assoc, mul_add]

theorem residual_blue (m : Modes) (d : K × K) :
    p.residual (flex m (p.blueCore d)) = m * bar (p.eyes d) := by
  sp_cut [Beacon.residual, flex, blueCore, eyes, v, bar] <;> karith

theorem eyes_left (d : K × K) :
    (p.eyes d).1.normSq = ((p.north d)^2 + p.v^2) / 4 := by
  sp_cut [eyes]; karith

theorem eyes_right (d : K × K) :
    (p.eyes d).2.normSq = ((p.south d)^2 + p.v^2) / 4 := by
  sp_cut [eyes]; karith

theorem north_zero : p.north 0 = p.u := by simp only [north, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero]
theorem south_zero : p.south 0 = p.u := by simp only [south, Prod.fst_zero, Prod.snd_zero, sub_zero]

theorem left_zero : (p.eyes 0).1.normSq = p.N / 4 := by rw [eyes_left, north_zero, N]
theorem right_zero : (p.eyes 0).2.normSq = p.N / 4 := by rw [eyes_right, south_zero, N]

namespace Ready

variable {p} {ℓ : K} (h : p.Ready ℓ)
include h

theorem u : Price 0 p.u := (pml h.dim h.time).sub h.back
theorem v : Price 0 p.v := pml h.dim h.radius.price
theorem N : ExactPrice 0 p.N :=
  ⟨by rw [Dial.N, sq, sq]; exact (pml h.u h.u).add (pml h.v h.v), h.low⟩

variable {s : K} {z : Sp}

theorem free₀ (hz : Ray s z) : p.Free p.α (p.send z 0) := by
  have ex := hz.exact
  have l : Low 0 (p.eyes 0).1 := by zprice [p.left_zero, h.low]
  have r : Low 0 (p.eyes 0).2 := by zprice [p.right_zero, h.low]
  have g : Low 0 (bar (modes z)) := by
    rw [bar]
    zprice [ex.low, valZ_modes z]
  refine ⟨h.dim, .pair ex.price ?_, ex.low, ?_, ?_⟩
  · simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul]
    exact psl (phalf .one) (psl h.back ex.price)
  · rw [blue_tw]
    change Low 0 ((bar (modes z)).1 * (p.eyes 0).1, (bar (modes z)).2 * (p.eyes 0).2)
    zprice [l,r,g]
  · rw [blue_tw, residual_blue]
    change Low 0 ((bar (modes z)).1 * conj _, (bar (modes z)).2 * conj _)
    zprice [l,r,g]

theorem step_send {s' : K} {w : Sp} (hw : Ray s' w) (hz : Price r (w - z))
    {d : K × K} (hd : Price r d) : Price r (p.send w d - p.send z 0) := by
  simp only [send, Prod.mk_sub_mk]
  refine .pair hz ?_
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul]
  rw [← smul_sub, add_smul, add_sub_right_comm, add_sub_right_comm, ← smul_sub]
  have g : Price 0 (poleMap w) := by
    rw [← price_modes, modes_pole]
    have k := price_modes.mpr hw.exact.price
    exact k.fst.pair k.snd.neg
  exact psl (phalf .one)
    (((psl h.back hz).add (psr hd.fst hw.exact.price)).add (psr hd.snd g))

variable [ArcTheory]

theorem free (hz : Ray s z) (hr : 0 < r) {d : K × K} (hd : Price r d) :
    p.Free p.α (p.send z d) :=
  (h.free₀ hz).move h.toValid ((h.step_send hz (by rw [sub_self]; exact .zero) hd).high hr)

theorem step (hz : Ray s z) (hr : 0 < r)
    {s' : K} {w : Sp} (hw : Ray s' w) (hs : Price r (w-z))
    {d : K × K} (hd : Price r d) :
    Price r (p.red w d - p.red z 0) ∧ Price r (p.blue w d - p.blue z 0) :=
  let i := Roll.id (h.free₀ hz).price
  let g := h.step_send hw hs hd
  ⟨((Roll.const h.price).flash i).lip hr g, (Roll.echo h.toValid (.const h.dim) i).lip hr g⟩

end Ready

def ruby (p : Dial) (W : Zond) : Modes := p.sound redCore W
def teal (p : Dial) (W : Zond) (d : K × K) : Modes := p.sound (p.blueCore d) W

variable (z : Sp) (d : K × K) (W : Zond)

theorem red_B : p.B (p.red z d, W) = (modes z).swap * p.ruby W := by
  change p.sound (det z) W = _
  rw [red_det, sound_flex, ruby]

theorem blue_B : p.B (p.blue z d, W) = bar (modes z) * p.teal W d := by
  rw [B, blue_form, sound_flex, teal]

theorem red_D : p.D (p.red z d, W) = (modes z).swap * p.ruby W := red_B ..
theorem blue_D : p.D (p.blue z d, W) = (modes z).swap * p.ruby W := red_B ..

end Dial

/-! ## Affine cancellation -/

theorem amp_plus (b : Modes) : amp b (1 * defect b) = b.1.normSq := by
  rw [amp, total, defect]; karith
theorem amp_minus (b : Modes) : amp b (-1 * defect b) = b.2.normSq := by
  rw [amp, total, defect]; karith

theorem pulse_self (x : Modes) : pulse x x = x.1.normSq * x.2.normSq := by
  sp_cut [pulse, beat]; karith

theorem pulse_smul_sq (c : K) (x y : Modes) :
    pulse (c • x) (c • y) = (c^2)^2 * pulse x y := by
  sp_cut [pulse, beat]; karith

theorem beat_mul (x y : Modes) : beat (x*y) = beat x * beat y := by
  simp only [beat, Prod.fst_mul, Prod.snd_mul, map_mul, mul_mul_mul_comm]

theorem beat_bar (x : Modes) : beat (bar x) = beat x.swap := by
  simp only [beat, bar, Prod.fst_swap, Prod.snd_swap, starRingEnd_self_apply, mul_comm]

namespace Ray

variable {s : K} {z : Sp} (hz : Ray s z) (x y : Modes)
include hz

theorem pulse_xy :
    pulse ((modes z).swap * x) (bar (modes z) * y) =
      ((1-s)*(1+s)) * pulse x y := by
  rw [pulse, beat_mul, beat_mul, beat_bar, map_mul,
    mul_mul_mul_comm, mul_comm (conj _) _, KC.mul_conj, beat, KC.normSq_mul,
    KC.normSq_conj, Prod.fst_swap, Prod.snd_swap, hz.minus, hz.plus, ← KC.smul_def,
    KC.smul_re, pulse]

theorem left : (((modes z).swap * x).1).normSq = (1-s) * x.1.normSq := by
  rw [Prod.fst_mul, KC.normSq_mul, Prod.fst_swap, hz.minus]

theorem right : (((modes z).swap * x).2).normSq = (1+s) * x.2.normSq := by
  rw [Prod.snd_mul, KC.normSq_mul, Prod.snd_swap, hz.plus]

theorem bleft : ((bar (modes z) * y).1).normSq = (1+s) * y.1.normSq := by
  simp only [Prod.fst_mul, bar, KC.normSq_mul, KC.normSq_conj, hz.plus]

theorem bright : ((bar (modes z) * y).2).normSq = (1-s) * y.2.normSq := by
  simp only [Prod.snd_mul, bar, KC.normSq_mul, KC.normSq_conj, hz.minus]

variable (p : Dial) (d : K × K) (W : Zond)
open Beacon Dial

theorem blind {w : Sp} (hw : Ray s w) :
    p.score (p.red z d,W) = p.score (p.red w d,W) ∧
      p.score (p.blue z d,W) = p.score (p.blue w d,W) := by
  simp only [score, δ, face, mean, amp, red_B, blue_B, red_D, blue_D, pulse_self,
    total, defect, hz.left, hz.right, hz.bleft, hz.bright, hz.pulse_xy,
    hw.left, hw.right, hw.bleft, hw.bright, hw.pulse_xy]
  exact ⟨rfl,rfl⟩

end Ray

def silk (L s : K) (x y : Modes) : K :=
  ((1-s)*x.1.normSq + (1+s)*x.2.normSq) / 2 *
    (L + (K.log x.2.normSq - K.log y.1.normSq)/2)
    + (1-s) * (x.1.normSq - pulse x y / y.1.normSq)/2

/-- Interpolation between 1 and 1/2 in the height interval. -/
def chord {A : Type} [Sub A] [Add A] [SMul K A] (s : K) (x y : A) : A :=
  x + (2*(1-s)) • (y-x)

theorem silk_affine (L s : K) (x y : Modes) :
    silk L s x y = chord s (silk L 1 x y) (silk L (1/2) x y) := by
  simp only [silk, chord, smul_eq_mul]; karith

namespace Ray

variable {s : K} {z : Sp} (hz : Ray s z) (x y : Modes)
include hz

theorem silk_eq (L : K) (hs : 1+s ≠ 0)
    (hx : x.2.normSq ≠ 0) (hy : y.1.normSq ≠ 0) :
    let u := (modes z).swap * x
    let v := bar (modes z) * y
    mean L u u (-1 * defect u) - mean 0 u v (1 * defect v) = silk L s x y := by
  have a (b c : K) :
      (1-s)*(1+s)*b / ((1+s)*c) = (1-s)*(b/c) := by
    rw [mul_comm (1-s), mul_assoc, mul_div_mul_left _ _ hs, mul_div_assoc]
  dsimp only
  rw [mean, mean, amp_minus, amp_plus, hz.pulse_xy, total,
    pulse_self, hz.left, hz.right, hz.bleft, K.log_mul hs hx, K.log_mul hs hy, a,
    mul_div_cancel_right₀ _ (mul_ne_zero hs hx), silk]
  karith

open Beacon Dial in
theorem silk_side (p : Dial) (d : K × K) (W : Zond) (hs : 1+s ≠ 0)
    (hx : (p.ruby W).2.normSq ≠ 0) (hy : (p.teal W d).1.normSq ≠ 0) :
    p.side (-1) (p.red z d,W) - p.side 1 (p.blue z d,W) =
      silk p.mark s (p.ruby W) (p.teal W d) := by
  simp only [side, δ, face, red_B, blue_B, red_D, blue_D]
  exact hz.silk_eq _ _ _ hs hx hy

end Ray

theorem normSq_smul (a : K) (x : KC) : (a • x).normSq = a^2 * x.normSq := by
  rw [KC.smul_def, KC.normSq_mul, KC.normSq_ofK]

namespace Dial

open Beacon

variable (p : Dial)

/-- Scalar denominator for the northern classical branch. -/
def dN (d : K × K) : K := p.north d ^ 2 + p.v ^ 2

def crossN (d : K × K) : K := p.north d * p.south d - p.v ^ 2

def plain (s : K) (d : K × K) : K :=
  p.mark + K.log 2 - K.log (p.dN d)/2 + (1-s)*(1+p.crossN d / p.dN d)/2

theorem dN_zero : p.dN 0 = p.N := by rw [dN, north_zero, N]
theorem crossN_zero : p.crossN 0 = p.u^2 - p.v^2 := by
  rw [crossN, north_zero, south_zero, sq p.u]

namespace Ready

variable {p} {ℓ : K} (h : p.Ready ℓ)
include h

theorem ruby_left : (p.ruby p.post.center).1.normSq = p.f := by
  rw [ruby, sound_center, Prod.smul_fst, normSq_smul, h.c_sq]
  change _ * KC.I.normSq = _
  rw [KC.normSq_I, mul_one]

theorem ruby_right : (p.ruby p.post.center).2.normSq = p.f := by
  rw [ruby, sound_center, Prod.smul_snd, normSq_smul, h.c_sq]
  change _ * (-KC.I).normSq = _
  rw [KC.normSq_neg, KC.normSq_I, mul_one]

theorem teal_left (d : K × K) : (p.teal p.post.center d).1.normSq = p.f * (p.dN d / 4) := by
  simp only [teal, sound_center, Prod.smul_fst, normSq_smul, h.c_sq, blueCore, eyes_left, dN]

theorem teal_right (d : K × K) :
    (p.teal p.post.center d).2.normSq = p.f * ((p.south d ^ 2 + p.v ^ 2)/4) := by
  simp only [teal, sound_center, Prod.smul_snd, normSq_smul, h.c_sq, blueCore, eyes_right]

theorem ruby_teal (d : K × K) :
    pulse (p.ruby p.post.center) (p.teal p.post.center d) =
      p.f^2 * (-p.crossN d / 4) := by
  rw [ruby, teal, sound_center, sound_center, pulse_smul_sq, h.c_sq]
  congr 1
  sp_cut [pulse, beat, redCore, blueCore, eyes, crossN]
  karith

theorem silk_center (s : K) {d : K × K} (hd : p.dN d ≠ 0) :
    silk p.mark s (p.ruby p.post.center) (p.teal p.post.center d) = p.f * p.plain s d := by
  have h4 : (4:K) ≠ 0 := by norm_num
  have lg : K.log 4 = 2*K.log 2 := by
    rw [show (4:K) = 2^2 by norm_num, K.log_pow, Nat.cast_ofNat]
  rw [silk, h.ruby_left, h.ruby_right, h.teal_left, h.ruby_teal,
    K.log_mul h.pos.ne' (div_ne_zero hd h4), K.log_div hd h4, lg,
    sq, mul_assoc, mul_div_mul_left _ _ h.pos.ne', ← mul_div_assoc,
    div_div_div_cancel_right₀ h4, plain]
  karith

variable {s : K} {z : Sp} (hz : Ray s z)
include hz

theorem side_eq (hs : 1+s ≠ 0) {d : K × K} (hd : p.dN d ≠ 0) :
    p.side (-1) (p.base (p.red z d)) - p.side 1 (p.base (p.blue z d)) =
      p.f * p.plain s d := by
  have u := h.pos.ne'
  rw [base, base, hz.silk_side, h.silk_center s hd]
  · exact hs
  · rwa [h.ruby_right]
  · rw [h.teal_left]; exact mul_ne_zero u (div_ne_zero hd (by norm_num))

theorem red_δ (d : K × K) : p.δ (p.base (p.red z d)) = -s*(2*p.f) := by
  rw [δ, base, red_B, defect, hz.left, hz.right, h.ruby_left, h.ruby_right]
  karith

end Ready

/-- Scale of blue power. -/
def strip : K := p.f * p.N/2

def level (s : K) (d : K × K) : K :=
  ((1+s)*p.dN d - (1-s)*(p.south d^2+p.v^2)) / (2*p.N)

namespace Ready

variable {p} {ℓ : K} (h : p.Ready ℓ)
include h

theorem strip : ExactPrice 0 p.strip := by
  rw [Dial.strip]; zprice [h.freq, h.N]

theorem N_pos : 0 < p.N :=
  lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) h.N.ne_zero.symm

theorem strip_pos : 0 < p.strip := half_pos (mul_pos h.pos h.N_pos)

theorem level_zero (s : K) : p.level s 0 = s := by
  rw [level, dN_zero, south_zero, ← Dial.N, div_eq_iff (mul_ne_zero two_ne_zero h.N.ne_zero)]
  karith

variable {s : K} {z : Sp} (hz : Ray s z)
include hz

theorem blue_δ (d : K × K) : p.δ (p.base (p.blue z d)) = p.strip * p.level s d := by
  rw [δ, base, blue_B, defect, hz.bleft, hz.bright, h.teal_left, h.teal_right,
    Dial.strip, level]
  have hn := h.N.ne_zero
  field_simp
  karith

theorem score₀ (hs : 0 ≤ s) :
    p.score (p.base (p.red z 0)) - p.score (p.base (p.blue z 0)) =
      p.f * p.plain s 0 := by
  rw [← h.side_eq hz (by positivity) (by rw [dN_zero]; exact h.N.ne_zero)]
  simp only [score, side, h.red_δ hz, h.blue_δ hz, h.level_zero,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (mul_nonneg zero_le_two h.pos.le)),
    abs_of_nonneg (mul_nonneg h.strip_pos.le hs), one_mul, neg_one_mul]

end Ready

/-! ## Constants and the quadrature -/

def cusp : K := p.u ^ 2 / p.N
def pole : K := -p.u / p.N
def a : K := (p.u^2 - p.v^2) / p.N
def b : K := 2 * (p.α * p.u) / (p.f * p.N)
def equator : K := p.pole * p.a

def quad : Y × Y := (arr2 0 p.a, arr2 0 p.b)

def rate (s : K) : K := p.equator + (p.pole-p.equator)*s
def wind (s : K) : K := p.pole + (1-s)*p.equator

def zeroRed := p.red (rod 0) 0
def zeroBlue := p.blue (rod 0) 0

theorem rod_modes_zero : modes (rod 0) = 1 := by
  rw [rod_modes, add_zero, sub_zero, K.sqrt_one, KC.ofK_one]; rfl

theorem zeroBlue_form : (p.zeroBlue).2.2 = p.blueCore 0 := by
  rw [zeroBlue, blue_form, rod_modes_zero, show bar 1 = 1 by simp [bar]]
  simp only [flex, one_mul, Prod.mk.eta]

namespace Ready

variable {p} {ℓ : K} (h : p.Ready ℓ)
include h

theorem q_zero : p.q (p.zeroBlue).2.2 = p.strip • p.quad := by
  have t : total (p.blueCore 0).2 = p.N/2 := by
    change total (p.eyes 0) = _
    rw [total, left_zero, right_zero]
    karith
  have avg' : avg (p.blueCore 0) = ((p.α*p.u:K) : KC) := by
    sp_cut [avg, fuse, blueCore, bar, eyes, north_zero, south_zero] <;> karith
  have hop' : hop (p.blueCore 0) = KC.mk 0 (p.α*p.v) := by
    sp_cut [hop, blueCore, eyes, north_zero, south_zero] <;> karith
  rw [zeroBlue_form, q, t, avg', hop', KC.mk_re, KC.mk_im, KC.ofK_re, KC.ofK_im, mul_zero,
    mul_zero, quad]
  apply Prod.ext
  · change (arr2 _ _ : Y) = p.strip • (arr2 _ _ : Y)
    refine funext (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
    · rw [Pi.smul_apply, arr2_0, arr2_0, smul_zero]
    rw [Pi.smul_apply, arr2_1, arr2_1, smul_eq_mul, Dial.strip, a]
    have hn := h.N.ne_zero
    field_simp
    rw [Dial.N, Dial.v]
    karith
  · change (arr2 _ _ : Y) = p.strip • (arr2 _ _ : Y)
    refine funext (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
    · rw [Pi.smul_apply, arr2_0, arr2_0, smul_zero]
    rw [Pi.smul_apply, arr2_1, arr2_1, smul_eq_mul, Dial.strip, b]
    have hn := h.N.ne_zero
    have hf := h.freq.ne_zero
    field_simp

theorem red_zero : p.δ (p.base p.zeroRed) = 0 := by
  rw [zeroRed, h.red_δ (rod_ray (by norm_num)), neg_zero, zero_mul]

theorem blue_zero : p.δ (p.base p.zeroBlue) = 0 := by
  rw [zeroBlue, h.blue_δ (rod_ray (by norm_num)), h.level_zero, mul_zero]

theorem quad_exact : ExactPrice 0 p.quad := by
  have g := (h.free₀ (rod_ray (s := 0) (by norm_num))).fair_echo h.toValid
  have ex := g.exact_q zero_lt_one
    (show Price 1 (p.δ (p.base p.zeroBlue)) by rw [h.blue_zero]; exact .zero)
  change ExactPrice 0 (p.q (p.zeroBlue).2.2) at ex
  rw [h.q_zero] at ex
  zprice [ex,h.strip]

theorem red_kick [ElemTheory] : p.kick (p.base p.zeroRed) = 0 := by
  have i : Ray 0 (rod 0) := rod_ray (by norm_num)
  rw [kick, h.red_zero, abs_zero]
  simp only [face, base, zeroRed, red_D, red_B]
  rw [difZ_mean]
  · rw [pulse_self, amp, total, i.left, i.right, h.ruby_left, h.ruby_right]
    simp only [sub_zero, add_zero, one_mul, add_self_div_two]
    have hn := h.freq.ne_zero
    field_simp
    karith
  · rw [amp, total, i.left, i.right, h.ruby_left, h.ruby_right]
    have hp := h.pos
    simp only [sub_zero, add_zero, one_mul, add_self_div_two]
    exact hp.ne'

theorem blue_kick [ElemTheory] :
    p.kick (p.base p.zeroBlue) * p.strip = p.f * p.cusp := by
  have i : Ray 0 (rod 0) := rod_ray (by norm_num)
  rw [kick, h.blue_zero, abs_zero]
  simp only [face, base, zeroBlue, blue_D, blue_B]
  have e : amp (bar (modes (rod 0)) * p.teal p.post.center 0) 0 = p.f*p.N/4 := by
    rw [amp, total, i.bleft, i.bright, h.teal_left, h.teal_right,
      dN_zero, south_zero, ← Dial.N]
    karith
  have hn := h.N.ne_zero
  have hf := h.freq.ne_zero
  rw [difZ_mean _ _ _ _ (by rw [e]; exact div_ne_zero (mul_ne_zero hf hn) (by norm_num)),
    e, i.pulse_xy, h.ruby_teal, total, i.left, i.right, h.ruby_left, h.ruby_right,
    crossN_zero, cusp, Dial.strip]
  field_simp
  rw [Dial.N]
  karith

theorem a : Price 0 p.a := by rw [Dial.a]; zprice [h.u, h.v, h.N]
theorem cusp : Price 0 p.cusp := by rw [Dial.cusp]; zprice [h.u, h.N]
theorem pole : Price 0 p.pole := by rw [Dial.pole]; zprice [h.u, h.N]
theorem equator : Price 0 p.equator := pml h.pole h.a

theorem rate {s : K} (hs : Price 0 s) : Price 0 (p.rate s) :=
  h.equator.add (pml (h.pole.sub h.equator) hs)

theorem wind {s : K} (hs : Price 0 s) : Price 0 (p.wind s) :=
  h.pole.add (pml (Price.one.sub hs) h.equator)

theorem wind_zero : p.wind 0 = p.cusp * (2*p.pole) := by
  rw [Dial.wind, Dial.equator, Dial.cusp, Dial.a]
  have hn := h.N.ne_zero
  field_simp
  rw [Dial.N]
  karith

theorem plain_zero (s : K) :
    p.plain s 0 = p.mark + K.log 2 - K.log p.N/2 + (1-s)*p.cusp := by
  rw [plain, dN_zero, crossN_zero, Dial.cusp]
  congr 1
  have hn := h.N.ne_zero
  field_simp
  rw [Dial.N]
  karith

/-! ## Taylor expansion -/

theorem plain_d [ElemTheory] (s : K) (k : K × K × K) :
    HasDifZ (fun v : K × K × K => p.plain v.1 v.2) (s,0) k
      (-(p.cusp*k.1 + p.rate s*k.2.1 + p.wind s*k.2.2)) := by
  have t := HasDifZ.id (x := (s,0)) (v := k)
  have x := t.snd.fst
  have y := t.snd.snd
  have n := ((HasDifZ.const p.u).sub (x.add y))
  have m := ((HasDifZ.const p.u).sub (x.sub y))
  change HasDifZ (fun v : K × K × K => p.north v.2) _ _ _ at n
  change HasDifZ (fun v : K × K × K => p.south v.2) _ _ _ at m
  have d := (n.pow 2).add (.const (p.v^2))
  have c := (n.mul m).sub (.const (p.v^2))
  change HasDifZ (fun v : K × K × K => p.dN v.2) _ _ _ at d
  change HasDifZ (fun v : K × K × K => p.crossN v.2) _ _ _ at c
  have hn := h.N.ne_zero
  have nz : p.dN 0 ≠ 0 := by rwa [dN_zero]
  have e := ((HasDifZ.const (p.mark + K.log 2)).sub
    ((d.log nz).div (.const 2) two_ne_zero)).add
    ((((HasDifZ.const 1).sub t.fst).mul ((HasDifZ.const 1).add (c.div d nz))).div
      (.const 2) two_ne_zero)
  refine e.congr_value ?_
  simp only [dN_zero, north_zero, south_zero, crossN_zero, Dial.cusp, Dial.rate, Dial.wind,
    Dial.equator, Dial.pole, Dial.a, zero_add, mul_zero, zero_sub, add_zero, sub_zero,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [Dial.N]
  karith

theorem level_err {s : K} {d : K × K} (hr : 0 < r) (hs : Price r s) (hd : Price r d) :
    Price (2*r) (p.level s d - (s + 2*p.pole*d.2)) := by
  have e : p.level s d - (s + 2*p.pole*d.2) =
      (-s*(2*p.u*d.1) + 2*d.1*d.2 + s*(d.1^2 + d.2^2)) / p.N := by
    rw [level, Dial.pole]
    have hn := h.N.ne_zero
    field_simp
    rw [dN, north, south, Dial.N]
    karith
  rw [e]
  zprice [h.N, h.u, hs, hd.fst, hd.snd, hr]

theorem roll_plain [ArcTheory] [ElemTheory] {s : K} (hs : Price 0 s) :
    Roll (s,0) (fun x => p.plain x.1 x.2) ∧
      Roll (0 : K × K) p.dN := by
  have t := Roll.id (.zero : Price 0 (0 : K × K))
  have n : Roll 0 p.north := (Roll.const h.u).sub (t.fst.add t.snd)
  have m : Roll 0 p.south := (Roll.const h.u).sub (t.fst.sub t.snd)
  have c : Price 0 (p.v^2) := by rw [sq]; exact pml h.v h.v
  have x : Roll 0 p.crossN := (n.mul m).sub (.const c)
  have d : Roll 0 p.dN := by
    unfold dN; simp only [sq]
    exact (n.mul n).add (.const (pml h.v h.v))
  have l : Low 0 (p.dN 0) := by rw [dN_zero]; exact h.low
  have g := Roll.id (hs.pair (.zero : Price 0 (0 : K × K)))
  exact ⟨((Roll.const (h.price.add (.log _))).sub
    ((d.log l).comp (x := (s,(0:K × K))) (f := Prod.snd) g.snd).half).add
    (((Roll.const .one).sub g.fst).mul ((Roll.const .one).add
      ((x.div d l).comp (x := (s,(0:K × K))) (f := Prod.snd) g.snd))).half, d⟩

variable [ArcTheory] [ElemTheory]

theorem low_dN {d : K × K} (hd : High 0 d) : Low 0 (p.dN d) :=
  (h.roll_plain .zero).2.low (by rw [dN_zero]; exact h.low) (by rwa [mem_disc, sub_zero])

theorem plain_error {s s' : K} {d : K × K} (hr : 0 < r)
    (hs : Price 0 s) (hstep : Price r (s'-s)) (hd : Price r d) :
    Price (2*r) (p.plain s' d - p.plain s 0 +
      (p.cusp*(s'-s) + p.rate s*d.1 + p.wind s*d.2)) := by
  have g := (h.roll_plain hs).1.quad (y := (s',d)) hr
    (.pair hstep (by change Price r (d-0); rwa [sub_zero]))
  simpa only [Prod.mk_sub_mk, (h.plain_d _ _).difZ, sub_zero, sub_neg_eq_add] using g

end Ready
end Dial

/-! ## Accuracy of radial readings -/

namespace Dial

open Beacon

structure Show (r m : ℝ) (ℓ : K) (p : Dial) (U V : Screen) : Prop
    extends Ready p ℓ, Run r m ℓ p.toBeacon U V

variable {m : ℝ} {ℓ : K} {p : Dial} {U V : Screen}

namespace Show

/-- Value with a shutter formula at every rod of the given height. -/
structure Reply (h : Show r m ℓ p U V) (s : K) (d : K × K) (x : KC) : Prop where
  range : |s| ≤ 1
  price : Price r d
  exchange {z : Sp} (hz : Ray s z) : h.toRun.Exchange (p.red z d) (p.blue z d) x

namespace Reply

variable {h : Show r m ℓ p U V} {s : K} {d : K × K} {x : KC}

theorem onRod (e : h.Reply s d x) :
    h.toRun.Exchange (p.red (Cusp.rod s) d) (p.blue (Cusp.rod s) d) x :=
  e.exchange (rod_ray e.range)

theorem of_exchange [ArcTheory] (hd : Price r d) {z : Sp} (hz : Ray s z)
    (e : h.toRun.Exchange (p.red z d) (p.blue z d) x) :
    h.Reply s d x := by
  refine ⟨hz.range,hd, fun hw => ?_⟩
  have f := h.free hw h.pitch.r_pos hd
  refine ⟨f.fair_flash h.toValid h.price,f.fair_echo h.toValid,fun g => ?_⟩
  rw [e.eq g]
  exact congrArg₂ (· - ·)
    (test_congr _ (fun _ _ => (hz.blind p d _ hw).1))
    (test_congr _ (fun _ _ => (hz.blind p d _ hw).2))

theorem uniq [ShutterTheory] (e : h.Reply s d x) {y : KC} (f : h.Reply s d y) :
    x = y := by
  obtain ⟨_,_,g⟩ := h.toRun.eventually_batch.exists
  exact (e.onRod.eq g).trans (f.onRod.eq g).symm

theorem leading [ArcTheory] [ElemTheory] [IntegrationTheory] [ShutterTheory]
    (e : h.Reply s 0 x) (hs : 0 ≤ s) :
    Price (r - 10*(10^50*m))
      (x - p.plain s 0 • flux (p.wave ℓ U) (p.wave ℓ V)) := by
  have a := e.onRod.leading
  rw [Beacon.flat, Beacon.flat, ← sub_smul, h.score₀ (rod_ray e.range) hs, mul_comm p.f, mul_smul] at a
  apply a.sub_trans
  rw [← smul_sub]
  have g : Price 0 s := Price.one.of_abs_le (by rw [abs_one]; exact e.range)
  exact psl (h.roll_plain g).1.start h.energy.sub_symm

end Reply
end Show

/-- Outside the equatorial layer, northern side. -/
structure Outer (r : ℝ) (s : K) : Prop where
  nonneg : 0 ≤ s
  outside : ¬ Price r s

variable {s : K}

theorem Outer.one (hr : 0 < r) : Outer r 1 :=
  ⟨zero_le_one, by zprice [hr]⟩

theorem Outer.half (hr : 0 < r) : Outer r (1/2) :=
  ⟨by norm_num, by zprice [hr]⟩

theorem Outer.eventually (o : Outer r s) :
    ∀ᶠ n in nhdsWithin 0 (Set.Ioi 0), Outer (r-n) s := by
  filter_upwards [eventually_price r s] with n hn
  exact ⟨o.nonneg, mt hn o.outside⟩

/-- Fixed strict sign σ. -/
structure Fixed (r : ℝ) (σ x : K) : Prop extends Tilt r σ x where
  out : ¬ Price r x

theorem Ready.red_fixed (h : p.Ready ℓ) {z : Sp} (hz : Ray s z) (o : Outer r s) :
    Fixed r (-1) (p.δ (p.base (p.red z 0))) := by
  rw [h.red_δ hz]
  have hp := h.pos
  exact ⟨⟨by rw [abs_neg, abs_one], fun _ => by
    rw [neg_one_mul, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr o.nonneg) (by positivity))]⟩, by zprice [o.outside,h.freq]⟩

theorem Ready.blue_fixed (h : p.Ready ℓ) {z : Sp} (hz : Ray s z) (o : Outer r s) :
    Fixed r 1 (p.δ (p.base (p.blue z 0))) := by
  rw [h.blue_δ hz, h.level_zero]
  exact ⟨⟨by rw [abs_one], fun _ => by
    rw [one_mul, abs_of_nonneg (mul_nonneg h.strip_pos.le o.nonneg)]⟩,
    by zprice [o.outside,h.strip]⟩

theorem Fixed.score [ArcTheory] {σ : K} {t t' : Toss} {W : Zond}
    (k : Fixed r σ (p.δ (p.base t))) (hr : 0 < r)
    (h : p.Fair ℓ t) (hd : Price r (t'-t)) (hw : Price r (ℓ • W)) :
    let x := p.patch ℓ t' W
    p.score x = p.side σ x ∧ amp (p.B x) (σ * p.δ x) ≠ 0 := by
  intro x
  have q : Price r (x-p.base t) := (patch_price hw).sub_trans (base_sub hd)
  refine ⟨h.safe.score_side hr k.toTilt k.out q, ?_⟩
  rw [k.move k.out (h.safe.roll_δ.lip hr q)]
  exact (low_amp (h.safe.move (q.high hr)).low).ne_zero

def sample (p : Dial) (ℓ : K) (s : K) (d : K × K) (W : Zond) :=
  let w := p.post.center + ℓ • W
  silk p.mark s (p.ruby w) (p.teal w d)

theorem Ready.sample [ArcTheory] (h : p.Ready ℓ) {z : Sp} (hz : Ray s z)
    {d : K × K} {W : Zond} (o : Outer r s) (hr : 0 < r)
    (hd : Price r d) (hw : Price r (ℓ • W)) :
    p.score (p.patch ℓ (p.red z d) W) - p.score (p.patch ℓ (p.blue z d) W)
      = p.sample ℓ s d W := by
  have f := h.free₀ hz
  have g := h.step hz hr hz (by rw [sub_self]; exact .zero) hd
  obtain ⟨a, na⟩ := (h.red_fixed hz o).score hr (f.fair_flash h.toValid h.price) g.1 hw
  obtain ⟨b, nb⟩ := (h.blue_fixed hz o).score hr (f.fair_echo h.toValid) g.2 hw
  rw [a, b]
  rw [δ, amp_minus, patch, red_B, hz.right] at na
  rw [δ, amp_plus, patch, blue_B, hz.bleft] at nb
  exact hz.silk_side _ _ _ (left_ne_zero_of_mul na) (right_ne_zero_of_mul na)
    (right_ne_zero_of_mul nb)

namespace Show.Reply

variable {h : Show r 0 ℓ p U V} {x y : KC} {d : K × K}

theorem sample [ArcTheory] (e : h.Reply s d x) {n : ℝ} {μ : Zond → KC}
    (g : Batch r 0 n ℓ p.toBeacon U V μ) (o : Outer (r-n) s) :
    x = test μ (p.sample ℓ s d) := by
  rw [e.onRod.eq g, reading, reading, ← test_sub]
  exact test_congr _ (fun _ hw => h.sample (rod_ray e.range) o g.s_pos
    (e.price.mono g.s_le) (g.move hw))

theorem affine [ArcTheory] [ShutterTheory]
    (e : h.Reply s d x) (o : Outer r s) {a b : KC}
    (i : h.Reply 1 d a) (j : h.Reply (1/2) d b) :
    x = chord s a b := by
  obtain ⟨_,⟨_,g⟩,l⟩ := (h.eventually_zero.and o.eventually).exists
  rw [e.sample g l, i.sample g (.one g.s_pos), j.sample g (.half g.s_pos),
    chord, ← test_sub, ← test_mul, ← test_add]
  exact test_congr _ (fun _ _ => silk_affine ..)

/-! ### Exterior errors -/

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [ShutterTheory]

theorem outer_plain (o : Outer r s) (i : h.Reply s 0 y) (e : h.Reply s d x) :
    Price (2*r) (x - y - (p.f*(p.plain s d - p.plain s 0)) • kip2 V U) := by
  have hz := rod_ray e.range
  have a := h.red_fixed hz o
  have b := h.blue_fixed hz o
  have g := h.step hz h.pitch.r_pos hz (by rw [sub_self]; exact .zero) e.price
  have k := i.onRod.accuracy a.toTilt b.toTilt e.onRod g.1 g.2
  simp only [model, ite_eq_right a.out, ite_eq_right b.out, ← sub_smul] at k
  have hs := (add_pos_of_pos_of_nonneg zero_lt_one o.nonneg).ne'
  rw [h.side_eq hz hs (h.low_dN (e.price.high h.pitch.r_pos)).ne_zero,
    h.side_eq hz hs (by rw [dN_zero]; exact h.N.ne_zero), ← mul_sub] at k
  exact k

theorem exterior [KIPTheory] (o : Outer r s) (i : h.Reply s 0 y) (e : h.Reply s d x) :
    Price (2*r) (x - y + (p.f * (p.rate s * d.1 + p.wind s * d.2)) • kip2 V U) := by
  have hs : Price 0 s := Price.one.of_abs_le (by rw [abs_one]; exact e.range)
  have g := h.plain_error h.pitch.r_pos hs (s' := s)
    (by rw [sub_self]; exact .zero) e.price
  rw [sub_self, mul_zero, zero_add] at g
  have a := psr (pml h.freq.price g) (h.bra.kip h.ket)
  rw [mul_add, add_smul] at a
  have k := (outer_plain o i e).add a
  rwa [← add_assoc, sub_add_cancel] at k

end Show.Reply

/-! ### Equatorial errors -/

def wavelet (p : Dial) (U V : Screen) : K → KC :=
  sweep U V p.quad

def pad (p : Dial) (s : K) (d : K × K) :=
  p.plain s d + p.cusp*p.level s d

def bend (p : Dial) (ℓ : K) (U V : Screen) (t : K) : KC :=
  (ℓ * (p.f * p.cusp)) • p.wavelet U V (t / ℓ)

namespace Ready

variable (h : p.Ready ℓ)
include h

theorem model [ElemTheory] (r : ℝ) (U V : Screen)
    {z : Sp} (hz : Ray s z) (hs : 1+s ≠ 0)
    {d : K × K} (hd : p.dN d ≠ 0) :
    p.model r ℓ U V (-1) p.zeroRed (p.red z d)
      - p.model r ℓ U V 1 p.zeroBlue (p.blue z d) =
    (p.f * p.pad s d) • kip2 V U - p.bend ℓ U V (p.level s d) := by
  have x : Price r (p.δ (p.base p.zeroRed)) := by rw [h.red_zero]; exact .zero
  have y : Price r (p.δ (p.base p.zeroBlue)) := by rw [h.blue_zero]; exact .zero
  rw [Beacon.model, ite_eq_left x, Beacon.model, ite_eq_left y,
    intercept, intercept, h.red_kick, zero_mul, zero_mul, zero_smul,
    add_zero, sub_zero, one_mul, ← sub_sub, ← sub_smul]
  rw [offset, h.blue_δ hz, h.q_zero, mul_div_assoc, sweep_scale, abs_of_pos h.strip_pos]
  rw [← mul_smul, ← mul_assoc _ p.strip, sub_sub_eq_add_sub]
  rw [add_sub_right_comm, h.side_eq hz hs hd, mul_comm _ ℓ, mul_assoc ℓ, h.blue_kick, pad,
    mul_add, mul_assoc]
  rfl

variable [ArcTheory] [ElemTheory]

theorem pad_error {d : K × K} (hr : 0 < r) (hs : Price r s) (hd : Price r d) :
    Price (2*r) (p.pad s d - p.pad 0 0 + p.equator*d.1) := by
  have k := h.plain_error hr Price.zero (s' := s) (by rwa [sub_zero]) hd
  rw [sub_zero, Dial.rate, mul_zero, add_zero, h.wind_zero] at k
  rw [pad, pad, h.level_zero]
  exact pvia (k.add (pml h.cusp (h.level_err hr hs hd))) (by karith)

end Ready

namespace Show.Reply

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [ShutterTheory]
variable {h : Show r 0 ℓ p U V} {x y : KC} {d : K × K}

theorem inner_plain (hs : Price r s) (i : h.Reply 0 0 y) (e : h.Reply s d x) :
    Price (2*r) (x-y - ((p.f*(p.pad s d - p.pad 0 0)) • kip2 V U -
      (p.bend ℓ U V (p.level s d) - p.bend ℓ U V 0))) := by
  have hz := rod_ray e.range
  have hw := rod_ray i.range
  have hr := h.pitch.r_pos
  have a : Tilt r (-1) (p.δ (p.base p.zeroRed)) := by
    rw [h.red_zero]; exact ⟨by rw [abs_neg, abs_one], fun _ => by rw [mul_zero, abs_zero]⟩
  have b : Tilt r 1 (p.δ (p.base p.zeroBlue)) := by
    rw [h.blue_zero]; exact ⟨by rw [abs_one], fun _ => by rw [mul_zero, abs_zero]⟩
  have g := h.step hw hr hz (rod_step e.range hs) e.price
  have eq := h.model r U V hw (by norm_num) (d := 0) (by rw [dN_zero]; exact h.N.ne_zero)
  rw [h.level_zero] at eq
  have hn : Low 0 (1+s) := by zprice [hs.high hr]
  rw [mul_sub, sub_smul, sub_sub_sub_comm (_ • _),
    ← h.model r U V hz hn.ne_zero (h.low_dN (e.price.high hr)).ne_zero, ← eq]
  exact i.onRod.accuracy a b e.onRod g.1 g.2

variable [KIPTheory] [PhaseTheory]

theorem interior (hs : Price r s) (i : h.Reply 0 0 y) (e : h.Reply s d x) :
    Price (2*r) (x-y + (p.f*(p.equator*d.1)) • kip2 V U +
      (p.bend ℓ U V (s + 2*p.pole*d.2) - p.bend ℓ U V 0)) := by
  have hr := h.pitch.r_pos
  let t := s + 2*p.pole*d.2
  have ht : Price 0 (t/ℓ) := by
    have q : Price r t := hs.add (pml (pml (.ofNat _) h.pole) e.price.snd)
    simpa only [sub_self] using q.div h.pitch.price.low
  have b := (h.level_err hr hs e.price).div h.pitch.price.low
  rw [sub_div, two_mul, add_sub_cancel_right] at b
  have g := (h.ket.roll_sweep h.bra h.quad_exact ht).lip hr b
  have pg : Price (2*r) (p.bend ℓ U V t - p.bend ℓ U V (p.level s d)) := by
    rw [bend, bend, ← smul_sub, two_mul]
    exact (pmr h.pitch.price.price (pml h.freq.price h.cusp)).smul g.sub_symm
  have a := psr (pml h.freq.price (h.pad_error hr hs e.price)) (h.bra.kip h.ket)
  rw [mul_add, add_smul] at a
  have k := (inner_plain hs i e).add (a.add pg)
  apply via k
  dsimp only [t]
  abel

theorem scaled (i : h.Reply 0 0 y) {t : K} (ht : Price 0 t) (e : h.Reply (ℓ*t) 0 x) :
    Price r (ℓ⁻¹ • (x-y) + (p.cusp*p.f) • (p.wavelet U V t - p.wavelet U V 0)) := by
  have g := interior (pmr h.pitch.price.price ht) i e
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_smul, add_zero, bend,
    mul_div_cancel_left₀ _ h.pitch.pos.ne', zero_div, ← smul_sub] at g
  have b := h.pitch.price.low.inv.smul g
  rwa [show -r + 2*r = r by ring, smul_add, ← mul_smul, inv_mul_cancel_left₀ h.pitch.pos.ne',
    mul_comm] at b

end Show.Reply
end Dial

/-! ## Dial settings -/

def arrow (n : KS2) : Sp := (2:K) • momUnit n

theorem arrow_dir (n : KS2) : Pack.dir (arrow n) = n := by
  rw [arrow, Pack.dir_smul two_ne_zero, (momUnit_spec n).1]

theorem arrow_ray (n : KS2) : Ray (n.1 2) (arrow n) := by
  have hz : erg (arrow n) = 1 := by
    rw [arrow, erg_smul, erg, (momUnit_spec n).2]
    norm_num
  have e := ray_of_erg hz
  rwa [arrow_dir] at e

namespace Beacon

variable (p : Beacon)

def land (L : K) : Dial := ⟨p,1,0,L-1⟩
def sea : Dial := ⟨p,0,-2,-1/2⟩

theorem land_u (L : K) : (p.land L).u = p.τ := by
  change 1 * p.τ - 0 = _; rw [one_mul, sub_zero]
theorem land_v (L : K) : (p.land L).v = p.β := one_mul _
theorem land_N (L : K) : (p.land L).N = p.τ^2 + p.β^2 := by rw [Dial.N, land_u, land_v]

theorem sea_u : p.sea.u = 2 := by
  change 0 * p.τ - -2 = _; rw [zero_mul, zero_sub, neg_neg]
theorem sea_v : p.sea.v = 0 := zero_mul _
theorem sea_N : p.sea.N = 4 := by rw [Dial.N, sea_u, sea_v]; ring
theorem sea_cusp : p.sea.cusp = 1 := by rw [Dial.cusp, sea_N, sea_u]; norm_num

theorem land_send (L : K) (z : Sp) : (p.land L).send z 0 = (z,0) := by
  simp only [Dial.send, land, Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, smul_zero]

theorem sea_send (z : Sp) : p.sea.send z 0 = (z,-z) := by
  simp only [Dial.send, sea, Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, ← mul_smul]
  rw [show (1/2:K)*-2 = -1 by norm_num, neg_one_smul]

end Beacon

namespace Run

variable {m : ℝ} {p : Beacon} {ℓ : K} {U V : Screen} (h : Run r m ℓ p U V) {L : K}

include h

theorem land (hl : Price 0 L) : Dial.Show r m ℓ (p.land L) U V := by
  refine ⟨⟨h.valid, Price.one, Price.zero, hl.sub .one, ?_⟩,h⟩
  rw [p.land_N]
  zprice +sign [h.valid.radius]

theorem sea : Dial.Show r m ℓ p.sea U V := by
  refine ⟨⟨h.valid, Price.zero, (Price.ofNat 2).neg, phalf Price.one.neg, ?_⟩,h⟩
  rw [p.sea_N]
  zprice []

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]

theorem land_reply (hl : Price 0 L) (n : KS2) {d : K × K} (hd : Price r d) :
    (h.land hl).Reply (n.1 2) d
      (afOpt L (p.wave ℓ U) (p.wave ℓ V) ((p.land L).send (arrow n) d)) := by
  refine .of_exchange hd (arrow_ray _) ?_
  have g := h.exchange_af hl zero_lt_one
    ((h.land hl).free (arrow_ray n) h.pitch.r_pos hd)
  rw [K.log_one, add_zero, Beacon.af, probe, inv_one, one_smul] at g
  exact g

theorem land_zero (hl : Price 0 L) (n : KS2) :
    (h.land hl).Reply (n.1 2) 0
      (afOpt L (p.wave ℓ U) (p.wave ℓ V) (arrow n,0)) := by
  simpa only [Beacon.land_send] using h.land_reply hl n Price.zero

theorem sea_reply [MomentTheory] {q : ℝ}
    (hu : RadBand q (p.wave ℓ U)) (hv : RadBand q (p.wave ℓ V)) (n : KS2) :
    h.sea.Reply (n.1 2) 0 (p.across ℓ U V n) := by
  refine .of_exchange .zero (arrow_ray _) ?_
  rw [Dial.red, Dial.blue, Beacon.sea_send]
  have f := h.sea.free₀ (arrow_ray n)
  rw [Beacon.sea_send] at f
  have g := h.exchange_across hu hv (arrow_ray n).energy f
  rw [arrow_dir] at g
  exact g

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
