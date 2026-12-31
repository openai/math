module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.Puff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog

/-!
# Vertical profiles

In the vertical parity sectors, the actual primary in each major ruling
has a limiting squeezed-Gaussian profile, while the minor ruling is negligible
even through the haze losses from its aspect ratio. So do its vertical motions
(after accounting for the infinitesimal displacement on the screen).
We record this with Schwartz estimates, and already get the signature among
the vertical motions. We also compute the limiting quadrature parameters and
Gaussian algebra factors needed at the simple crossings (both for pairings
of motions and for the torch).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Gen

-- Internal; same ambient toolkit throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair]

class KiteKit : Prop where
  [toMastKit : MastKit]
  [toSobTheory : SobTheory]
  [toRotateTheory : RotateTheory]
  [toRender : RenderIntegrationTheory]
  [toGauge : GaugeBook]

theorem KiteKit.provider
    [MastKit] [SobTheory] [RotateTheory] [RenderIntegrationTheory] [GaugeBook] :
    KiteKit := .mk
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Skiff.KiteKit.provider

open KiteKit in
attribute [scoped instance] toMastKit toSobTheory toRotateTheory toRender toGauge

variable [KiteKit]

namespace Kite
open scoped ZoomCalc.FPrice ZoomCalc.KGrow
open Puff Deck

private lemma dust : slipRoot ≺ₖ 1 := by
  have h : Mem.slip ≺ₖ 1 := by kgrow [show KHuge _ from Mem.slip_large]
  have u : K.log Mem.slip ≤ 0 := by
    simpa using K.log_le_log Mem.slip_pos (show Mem.slip ≤ 1 by
      simpa [abs_of_pos Mem.slip_pos] using h.lt.le)
  have a : Mem.slip.log / 8 ≤ 0 := div_nonpos_of_nonpos_of_nonneg u (by norm_num)
  have b := add_nonpos a a
  have c := add_nonpos b b
  have sqe {x : K} (hx : x ≤ 0) : K.exp x ^ 2 = K.exp (x+x) := by
    rw [K.exp_add (.of_nonpos hx) (.of_nonpos hx), sq]
  have : ((slipRoot^2)^2)^2 = Mem.slip := by
    rw [slipRoot, sqe a, sqe b, sqe c]
    ring_nf
    exact K.exp_log Mem.slip_pos
  kgrow [h, this]

def veil (i : Side) := if i.2 then haze else Ultra.Budget.base

def stretch := (K.sqrt (K.real squeeze))⁻¹
def span (j : Chamber) := (scale (major j) 0)⁻¹ * stretch

/-- Ideal angular squared width. -/
def yard (j : Chamber) := 1 / (book.g * book.ip j ^ 2)

def bright (i : Side) := if i.2 then 0 else gain i
def core (i : Side) := pad (bright i) (span i.1)
def spark (i : Side) := strength i ^ 2

lemma yard_pos (j) : 0 < yard j :=
  one_div_pos.mpr (mul_pos book_good.g_pos (pow_pos (book_good.ip_pos j) _))

lemma span_shadow (j) : Shadows (span j ^ 2) (yard j) := by
  have b : Shadows (K.real squeeze) book.g := by
    rw [show book.g = _ from GaugeBook.squeeze _]; exact .real _
  have t := (b.sqrt.inv (Real.sqrt_pos.mpr book_good.g_pos).ne')
  convert! (((scale_major j).inv (book_good.ip_pos j).ne').mul t).pow 2 using 1
  rw [yard, mul_pow, inv_pow, inv_pow, Real.sq_sqrt book_good.g_pos.le]
  ring

lemma span_ne (j) : span j ≠ 0 :=
  fun h => (span_shadow j).ne_zero (yard_pos j).ne' (by rw [h]; norm_num)

lemma veil_thin (i) : veil i ≤ thin := by
  unfold veil
  split
  · exact haze_le_thin
  · exact Ultra.Budget.base_le _

lemma spark_shadow (i) : Shadows (bright i ^ 2) (spark i) := by
  unfold bright
  split
  · rename_i h
    rw [spark, strength, weight, ite_eq_left h, zero_div, Real.sqrt_zero]
    exact (Shadows.zero).pow 2
  · exact (gain_shadow i).pow 2

lemma bright_minor (j) : bright (minor j) = 0 := rfl

lemma spark_minor (j) : spark (minor j) = 0 := by
  simp [spark, strength, weight, minor]

lemma spark_rate (i) : rate i * spark i = weight i :=
  (mul_comm ..).trans (strength_ident i)

lemma scale_level (i) : scale i 0 ≐ₖ[veil i] 1 := by
  rcases i with ⟨i, _|_⟩
  · exact (scale_major i).keelUnit (book_good.ip_pos i).ne'
  · exact scale_unit _

lemma canvas_mist (i) : Mist (veil i) (canvas i) (core i) := by
  rcases i with ⟨i, _|_⟩
  · let j := major i
    have r : Mist .base (UniformPair.u j) squeezed :=
      ⟨(UniformPair.tame _).band.softZ,
        squeezed_eq_qDil.symm ▸ soft_qDil softZ_kVac _,
        (schwartzCap_iff_sob.mp (UniformPair.tame _)).2,
        fun n => ((schwartzCap_iff_sob.mp (UniformPair.narrow i)).2 n).trans_strict dust,
        fun e => (e rfl).elim⟩
    have r' := r.shift pitch_pos (veil_thin j)
      ((seed_band j).sub (UniformPair.tame _).band) (Pale.Image.close j)
    change Mist .base (qDil (scale j 0)⁻¹ (gain j • Pale.seed j)) (gain j • qDil (span i) kVac)
    rw [span, qDil_mul, stretch, ← squeezed_eq_qDil, qDil_smulK]
    exact (r'.dil (by
      change _ ≐ₖ[veil j] 1
      kgrow [scale_level j])).smulK (gain_shadow j).keelBound
  · let j := minor i
    change Mist haze (qDil (scale j 0)⁻¹ (stock j)) (pad 0 _)
    rw [pad, zero_smul, ← qDil_zero_state (scale j 0)⁻¹]
    apply Mist.dil _ (by kgrow [scale_unit j])
    refine Mist.faintly (stock_band j).softZ fun n => ?_
    rw [stock, sob_smulK]
    kgrow [weak_gain i, (lowTame_iff_sob.mp (Pale.Theory.tame j)).2 n]

/-! ## Vertical generator on the screen -/

variable {i : Side} {k : K} {d : Gen} {u : Screen}

def heave (i : Side) (k : K) (d : Gen) (u : Screen) :=
  plume • sprit i k d u

def surge (i : Side) (d : Gen) : KC := d.kick i * ↑(g i 0)

/-- Displacement, position and frequency parts. -/
def sail : Gen → ℂ
  | .boost => 1
  | .tilt s => -Complex.I * (if s then 1 else -1) * ↑(Real.sqrt 2)⁻¹
  | _ => 0

def yaw (i : Side) : Gen → ℝ
  | .z => -rate i
  | .boost => -book.T i.1 * rate i
  | .tilt _ => (Real.sqrt 2)⁻¹ * (arm i * rate i)
  | _ => 0

def cast (i : Side) (d : Gen) : Screen → Screen :=
  Puff.drift d.move (surge i d)

lemma half_shadow : Shadows half (Real.sqrt 2)⁻¹ :=
  (Shadows.ofNat 2).sqrt.inv (by positivity)

lemma sail_shadow (d) : Shadows d.move (sail d) := by
  cases d
  case boost => exact Shadows.one
  case tilt s =>
    have e : Shadows (↑(shade s) : KC) (if s then 1 else -1) := by
      cases s
      · simpa [shade] using (Shadows.one (A := K)).neg.ofK
      · simpa [shade] using (Shadows.one (A := K)).ofK
    unfold Gen.move sail
    exact (Shadows.I.neg.mul e).mul half_shadow.ofK
  all_goals exact Shadows.zero

lemma yaw_shadow (i d) : Shadows (surge i d) (↑(yaw i d) : ℂ) := by
  have x := (beta_shadow i).inv (arm_ne i)
  have y : Shadows (Fan.line i).τ (book.T i.1) := time_shadow _
  cases d
  case z =>
    unfold surge yaw Gen.kick
    have w := x.neg.mul (g_shadow i)
    rw [neg_mul, neg_mul, inv_mul_cancel_left₀ (arm_ne i)] at w
    simpa only [KC.ofK_mul, KC.ofK_neg, neg_mul] using w.ofK
  case boost =>
    unfold surge yaw Gen.kick
    have w := (y.neg.mul x).mul (g_shadow i)
    rw [mul_assoc (-book.T _), inv_mul_cancel_left₀ (arm_ne i)] at w
    simpa only [KC.ofK_mul, KC.ofK_neg] using w.ofK
  case tilt =>
    unfold surge yaw Gen.kick
    simpa only [KC.ofK_mul] using (half_shadow.mul (g_shadow i)).ofK
  all_goals
    simp [surge, yaw, Gen.kick]
    exact Shadows.zero

lemma twin_move (d : Gen) : d.twin.move = conj d.move := by
  cases d <;> simp [Gen.move, Gen.twin]

lemma twin_surge (i d) : surge i d.twin = conj (surge i d) := by
  rw [surge, surge, map_mul, KC.conj_ofK]
  congr 1
  cases d <;> simp only [Gen.kick, Gen.twin, map_mul, map_neg, KC.conj_ofK, map_zero]

lemma twin_sail (d) : sail d.twin = conj (sail d) :=
  (sail_shadow _).uniq (by rw [twin_move]; exact (sail_shadow d).conj)

lemma twin_yaw (i d) : yaw i d.twin = yaw i d := by cases d <;> rfl

structure Tiny (k : K) : Prop where
  int : IntK k
  price : Price 0 k

lemma Tiny.good (h : Tiny k) : GoodK k := .of_high h.int (h.price.high (by norm_num))

lemma Tiny.zero : Tiny 0 := ⟨IntK.zero, Price.zero⟩

lemma Tiny.step (d : Gen) : Tiny d.step := ⟨(step_ok d).1, step_price d⟩

lemma Tiny.neg (h : Tiny k) : Tiny (-k) := ⟨h.int.neg, h.price.neg⟩

lemma Tiny.add {l} (h : Tiny k) (g : Tiny l) : Tiny (k+l) :=
  ⟨h.int.add g.int, h.price.add g.price⟩

lemma heave_band (i d) (tk : Tiny k) (bu : Band 0 u) :
    Band 0 (heave i k d u) :=
  (go_wrap i d tk.good (tk.add (.step d)).good bu true).1.const_smul plume

lemma cast_band (i d) (bu : Band 0 u) : Band 0 (cast i d u) := by
  have eq : cast i d u = -d.move • (fun y => difZ u y north) +
      (KC.I * surge i d) • (fun y : Y => y 1 • u y) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, KC.smul_def, cast, drift, mul_assoc]
  rw [eq]
  exact ((bu.difZ _).const_smul (-d.move)).add
    ((bu.smul_of_right (LiftsOn.id.apply 1) (fun _ => Hol.id.apply 1)).const_smul
      (KC.I * surge i d))

abbrev Trim := Sideband.Fit

lemma heave_trim (i) (hd : d.Vertical) (tk : Tiny k) (bu : Trim u) :
    Trim (heave i k d u) := by
  refine ⟨heave_band i d tk bu.band, ?_⟩
  have p := sprit_vert i tk.good hd bu.band bu.price
  simpa [heave] using (p.mono (by simpa using pitch_pos.le)).add
    (gust_price i tk.good bu.band bu.price d)

lemma heave_cast (i) (hd : d.Vertical) (tk : Tiny k) (bu : Trim u) :
    Price pitch (heave i k d u - cast i d u) := by
  rw [← sub_add_sub_cancel _ (gust i k d u)]
  apply Price.add (by simpa [heave] using sprit_vert i tk.good hd bu.band bu.price)
  change Price pitch (gust i k d u - gust i 0 d u)
  intro y
  have e : (gust i k d u - gust i 0 d u) y =
      KC.I * d.kick i * ↑(g i k - g i 0) * ↑(y 1) * u y := by
    rw [Pi.sub_apply]
    unfold gust shiftOp
    rw [KC.ofK_sub]
    ring
  rw [e]
  by_cases h : Price (-0) y
  · fprice [g_diff i (tk.price.sub Price.zero), d.kick_cost i, bu.price,
      show Price (-0) (y 1) from h _] with [pitch_pos]
  · rw [bu.band.eq_zero h, mul_zero]
    exact Price.zero

lemma heave_mist {v} (hd : d.Vertical) (tk : Tiny k) (bu : Trim u) (h : Mist (veil i) u v) :
    Mist (veil i) (heave i k d u) (cast i d v) := by
  have m : Mist (veil i) (cast i d u) (cast i d v) :=
    h.drift (sail_shadow d).norm.keelBound.up (yaw_shadow i d).norm.keelBound.up
  exact m.shift pitch_pos (veil_thin i)
    ((heave_band i d tk bu.band).sub (cast_band i d bu.band))
    (heave_cast i hd tk bu)

/-! ## Pennons and carriers -/

/-- Motion screen, i.e. actual screen slot of the perturbed state. -/
def pennon (i : Side) (d : Gen) : Screen := heave i 0 d (canvas i)

lemma canvas_trim (i) : Trim (canvas i) := ⟨canvas_band i, canvas_price i⟩

lemma pennon_trim (i) (hd : d.Vertical) : Trim (pennon i d) :=
  heave_trim i hd .zero (canvas_trim i)

lemma enter_pennon (i d) : enter i d.step (spar i d) = pennon i d := enter_spar i d

lemma pennon_wrap (i) (hd : d.Vertical) :
    wrap i d.step false (pennon i d) = plume • motion i d := by
  rw [motion_wrap, hd, pennon, heave, wrap_ksmul]

lemma pennon_mist (i) (hd : d.Vertical) :
    Mist (veil i) (pennon i d) (cast i d (core i)) :=
  heave_mist hd .zero (canvas_trim i) (canvas_mist i)

variable {a : Bool}

lemma enter_trim (i) (hk : GoodK k) (hu : Trim u) : Trim (enter i k u) :=
  ⟨enter_band i hk hu.band, enter_price i hk hu.price⟩

lemma hel_trim (hu : Trim u) (a) (j) : Trim (pairHel a u j) := by
  refine ⟨band_pairHel hu.band a j, ?_⟩
  fin_cases j
  · exact hu.price
  intro y
  change Price 0 (shade a • u (yflip y))
  cases a
  · simpa [shade] using (hu.price (yflip y)).neg
  · simpa [shade] using hu.price (yflip y)

lemma enter_hel (i k u a j) :
    enter i k (pairHel a u j) = pairHel a (enter i k u) j := by
  fin_cases j
  · rfl
  · simp [pairHel, enter, flip_dil, qDil_smulK]

lemma packet_hel (i) (hk : GoodK k) (hu : Band 0 u) (a) :
    packet i k a u = half • ∑ j, (Pale.key i j).put plume (pairHel a u j) (g i k) := by
  rw [packet_wrap, wrap_hat i hk (enter_band i hk hu), hat, Line.render]
  simp_rw [Sideband.Key.put, env, enter_hel, page_pack]
  rw [← Finset.smul_sum]
  rfl

lemma hel_stock (i j) : Price pitch (pairHel true (stock i) j - stock i) := by
  fin_cases j
  · change Price pitch (stock i - stock i); rw [sub_self]; exact .zero
  simpa [pairHel, shade] using stock_even i

lemma hel_spar (i) (hd : d.Vertical) (j) :
    Price pitch (pairHel false (spar i d) j - spar i d) := by
  fin_cases j
  · change Price pitch (spar i d - spar i d); rw [sub_self]; exact .zero
  simpa [pairHel, shade, sub_eq_add_neg, add_comm] using (spar_parity i hd).neg

private lemma mix_mist {l} {r z} (tk : Tiny k) (tl : Tiny l) (hu : Trim u) (hz : Trim z)
    (e : Price pitch (z-u)) (h : Mist (veil i) (enter i k u) r) :
    Mist (veil i) (enter i l z) r := by
  apply h.shift pitch_pos (veil_thin _)
    ((enter_trim _ tl.good hz).band.sub (enter_trim _ tk.good hu).band)
  rw [← sub_add_sub_cancel _ (enter i l u)]
  apply Price.add
  · simpa only [enter, qDil_sub_state] using enter_price i tl.good e
  · exact (enter_diff i tl.good tk.good (tl.price.sub tk.price) hu.band hu.price).mono
      (by linarith [pitch_pos])

lemma stock_mist (i) (tk : Tiny k) (j) :
    Mist (veil i) (enter i k (pairHel true (stock i) j)) (core i) :=
  mix_mist .zero tk (stock_fit i) (hel_trim (stock_fit i) _ j)
    (hel_stock i j) (canvas_mist i)

lemma spar_mist (i) (hd : d.Vertical) (tk : Tiny k) (j) :
    Mist (veil i) (enter i k (pairHel false (spar i d) j)) (cast i d (core i)) :=
  mix_mist (.step d) tk (spar_fit i hd) (hel_trim (spar_fit i hd) _ j)
    (hel_spar i hd j) (enter_pennon i d ▸ pennon_mist i hd)

lemma hel_canvas (i j) : Mist (veil i) (pairHel true (canvas i) j) (core i) :=
  enter_hel .. ▸ stock_mist i .zero j

lemma hel_pennon (i) (hd : d.Vertical) (j) :
    Mist (veil i) (pairHel false (pennon i d) j) (cast i d (core i)) := by
  rw [← enter_pennon, ← enter_hel]
  exact spar_mist i hd (.step d) j

/-! ## Signature -/

lemma kip_pennon {r s : Gen} (i) (eq : r.step = s.step)
    (hr : r.Vertical) (hs : s.Vertical) :
    kip2 (motion i r) (motion i s) = kip2 (pennon i r) (pennon i s) := by
  rw [← spar_ray, ← spar_ray, ← enter_pennon, ← enter_pennon, eq, hr, hs,
    Pale.Theory.kip2_ray i (step_ok s) _ (spar_band ..) (spar_band ..)]
  exact (kip2_qDil (spar_band .. |>.softZ) (spar_band .. |>.softZ)
    (scale_inv i (step_ok s)).ne_zero).symm

private lemma pad_skew (A : K) {s : K} (hs : s ≠ 0) (a b c d : KC) (y : Y) :
    conj (drift a b (pad A s) y) * drift c d (pad A s) y -
      conj (drift (conj c) (conj d) (pad A s) y) *
        drift (conj a) (conj b) (pad A s) y =
    (KC.I * (conj a * d - conj b * c) * ↑(A^2)) * ↑(y 1 * coat1 (s^2) y) := by
  simp only [pad_drift, hand, map_mul, map_add, map_div₀, map_pow, KC.conj_I,
    KC.conj_ofK, starRingEnd_self_apply, coat1, KC.ofK_mul, KC.ofK_div, KC.ofK_pow,
    KC.ofK_ofNat]
  have h := pad_mass A hs y
  rw [KC.ofK_mul, KC.ofK_pow] at h
  linear_combination
    ((y 1 : KC)^2 * (2 / (s : KC)^2) * KC.I * (conj a * d - conj b * c)) * h

open MeasureTheory

private lemma gust_mean {v : ℝ} (hv : 0 < v) :
    (∫ x, x * gust1 v x) = 1 := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (d_gust1 (v := v))
    (damp_gust2 hv).i.neg (damp_gust1 hv).i
  rw [integral_neg, neg_eq_zero] at h
  simpa [gust2, integral_const_mul, integral_sub (damp_gust1 hv).x (damp_snow hv).i,
    snow_integral hv, hv.ne', sub_eq_zero] using h

private lemma dif_mist {b : Ultra.Budget} {f g p q : Screen}
    (h : Mist b f p) (k : Mist b g q) : Mist b (f-g) (p-q) := by
  simpa [sub_eq_add_neg] using h.add (k.smulK (c := -1) (by kgrow []))

lemma twin_vert (hd : d.Vertical) : d.twin.Vertical :=
  (d.twin_change true).trans hd

def snap (i : Side) (r s : Gen) :=
  Complex.I * (conj (sail r) * yaw i s - conj (yaw i r : ℂ) * sail s) * spark i

lemma snap_shadow {d : Deck} (r s : Rib d) (hv : d.b = false) (i) :
    Shadows (bell (r.oar i) (s.oar i)) (snap i r.gen s.gen) := by
  have vr : r.gen.Vertical := r.parity.trans hv
  have vs : s.gen.Vertical := s.parity.trans hv
  have eq := r.step.trans s.step.symm
  have eq' : s.gen.twin.step = r.gen.twin.step := by
    rw [Gen.twin_step, Gen.twin_step, eq]
  rw [(r.solo i).ring, r.fore, r.rear, s.fore, s.rear, kip_pennon i eq vr vs,
    kip_pennon i eq' (twin_vert vs) (twin_vert vr), kip2_kc, kip2_kc, ← integralZ_sub]
  have m := dif_mist ((pennon_mist i vr).star.mul (pennon_mist i vs))
    ((pennon_mist i (twin_vert vs)).star.mul (pennon_mist i (twin_vert vr)))
  have p := yard_pos i.1
  have h := flutter p (G := fun x => x) (H := gust1 (yard i.1)) (snap i r.gen s.gen)
  rw [gust_mean p, Complex.ofReal_one, mul_one] at h
  rw [← h]
  refine m.wisp.limit (by fun_prop) (fun y x t => m.shadow ?_)
  dsimp only [Pi.sub_apply, Pi.mul_apply, cast, core]
  rw [twin_move, twin_surge, twin_move, twin_surge, pad_skew _ (span_ne _)]
  exact ((Shadows.I.mul
    (((sail_shadow _).conj.mul (yaw_shadow i _)).sub
      ((yaw_shadow i _).conj.mul (sail_shadow _)))).mul (spark_shadow i).ofK).mul
      ((t.apply 1).mul (coat1_sh p (span_shadow _) t)).ofK

/-! ## Simple crossings

These formulas organize all occurrences of `cusp` for the pairing of
motion columns at distinct chambers. Frequency staggering within a column
means that even after implementing the displacement, we don't add the
ket and bra variations until *after* taking shadows.
-/

namespace Flake

open WGeo.Prime (pose)
open Real

variable {j : Side}

def gap (i j : Side) := book.T i.1 - book.T j.1
def width (i j : Side) := √(gap i j ^ 2 + (arm i + arm j)^2)
def S (i j : Side) := gap i j / width i j
def C (i j : Side) := (arm i + arm j) / width i j
def stepper (i j : Side) : ℂ := C i j + Complex.I * S i j

def bowl (i : Side) := (Pale.key i 0).bowl 0
def root (i j : Side) := (bowl i).root (bowl j)
def B (i j : Side) := (bowl i).span (bowl j)

lemma width_swap (i j) : width j i = width i j := by
  unfold width gap
  rw [add_comm (arm j), ← neg_sub (book.T i.1), neg_sq]

lemma C_swap (i j) : C j i = C i j := by
  unfold C
  rw [width_swap i j, add_comm (arm j)]

lemma S_swap (i j) : S j i = -S i j := by
  unfold S gap
  rw [width_swap i j, ← neg_div, neg_sub]

lemma B_shadow (i j) : Shadows (B i j) (width i j) := by
  rw [width, add_comm]
  exact (((beta_shadow i).add (beta_shadow j)).pow 2 |>.add
    (((time_shadow i.1).sub (time_shadow j.1)).pow 2)).sqrt

variable (h : i.1 ≠ j.1)
include h

lemma gap_ne : gap i j ≠ 0 := sub_ne_zero.mpr (book_good.T_inj.ne h)

lemma width_pos : 0 < width i j := by
  have := gap_ne h
  unfold width
  positivity

lemma width_sq : width i j ^ 2 = gap i j ^ 2 + (arm i + arm j)^2 :=
  Real.sq_sqrt (by positivity)

lemma S_ne : S i j ≠ 0 := div_ne_zero (gap_ne h) (width_pos h).ne'

variable [CLogTheory]

lemma halfCos : Shadows (K.cos (root i j / 2)) (C i j) := by
  rw [root, (eq_div_iff ((B_shadow i j).ne_zero (width_pos h).ne')).mpr (Bowl.root_spec ..).2.1]
  exact ((beta_shadow i).add (beta_shadow j)).div (B_shadow i j) (width_pos h).ne'

lemma halfSin : Shadows (K.sin (root i j / 2)) (S i j) := by
  rw [root, (eq_div_iff ((B_shadow i j).ne_zero (width_pos h).ne')).mpr (Bowl.root_spec ..).2.2]
  exact ((time_shadow _).sub (time_shadow _)).div (B_shadow i j) (width_pos h).ne'

lemma jump : Shadows (1 - K.cos (root i j)) (2 * S i j ^ 2) := by
  rw [show 1 - K.cos (root i j) = 2 * K.sin (root i j / 2)^2 by
    nth_rw 1 [← add_halves (root i j)]
    rw [K.cos_add]
    linear_combination -(K.sin_sq_add_cos_sq (root i j / 2))]
  exact (Shadows.ofNat 2).mul ((halfSin h).pow 2)

lemma leap : Shadows (KC.phase (root i j)) (stepper i j^2) := by
  rw [← add_halves (root i j), KC.phase_add, ← sq]
  apply Shadows.pow
  rw [show KC.phase (root i j / 2) =
    ↑(K.cos (root i j / 2)) + KC.I * ↑(K.sin (root i j / 2)) by apply KC.ext <;> simp]
  exact (halfCos h).ofK.add (Shadows.I.mul (halfSin h).ofK)

end Flake

lemma f0_shadow (i) (tk : Tiny k) : Shadows (f0 i k) (rate i) := by
  exact (show Shadows (f0 i 0) (rate i) by rw [f0_zero]; exact f_shadow i).keelPrice
    (f0_diff i (tk.price.sub Price.zero)) (by linarith [pitch_pos])

lemma f0_level (i) (tk : Tiny k) : f0 i k ≐ₖ[veil i] 1 := by
  have h : Pose.f i ≐ₖ[veil i] 1 := by
    rcases i with ⟨i, _|_⟩
    · exact (f_shadow (major i)).keelUnit (fp_pos i).ne'
    · exact f_unit (minor i)
  have g : f0 i k - Pose.f i ≺ₖ[veil i] 1 := by
    apply KStrict.mono _ (veil_thin i)
    rw [← f0_zero]
    kgrow [pitch_pos, f0_diff i (tk.price.sub Price.zero)]
  kgrow [h, g]

lemma scatter_pos {w α τ : ℝ} (hw : 0 < w) (e : τ ≠ 0) :
    0 < scatter w α τ := by unfold scatter; positivity

/-- Data for the quadratures we need in the leg and in the torch.
`t` here is still to be divided by the physical frequency.
Use fictitious values on the right even in faint rulings. -/
lemma lock (i) (tk : Tiny k) {a t : K} {α τ v : ℝ}
    (da : Shadows a α) (dt : Shadows t τ) (ne : τ ≠ 0)
    (e : scatter (yard i.1) α (τ / book.fp i.1) = v) :
    Focus (veil i) (bright i) (span i.1) a (t / f0 i k)
      (spark i) (yard i.1) α (τ / book.fp i.1) v where
  size := by
    have h := f0_level i tk
    have w : a ≲ₖ[veil i] 1 := da.keelBound.up
    have x : t ≐ₖ[veil i] 1 := ⟨(dt.keelUnit ne).1.up, (dt.keelUnit ne).2.up⟩
    simp only [KC.abs, KC.normSq_apply, KC.mk_re, KC.mk_im]
    kgrow [w, x, h]
  ne := span_ne _
  wide := yard_pos _
  pos := e ▸ scatter_pos (yard_pos _) (div_ne_zero ne (fp_pos _).ne')
  view := by
    rcases i with ⟨i, _|_⟩
    · exact .inr ⟨spark_shadow _, span_shadow _, da,
        dt.div (f0_shadow (major i) tk) (fp_pos i).ne', e⟩
    · exact .inl ⟨rfl, spark_minor i⟩

namespace Flake

variable {j : Side}

def az (i j : Side) := arm i * C i j - width i j / 2
def t (i j : Side) := -S i j / book.fp i.1
def spread (i j : Side) := scatter (yard i.1) (az i j) (t i j)

lemma spread_pos (h : i.1 ≠ j.1) : 0 < spread i j :=
  scatter_pos (yard_pos _) (div_ne_zero (neg_ne_zero.mpr (S_ne h)) (fp_pos _).ne')

structure Vista (i j : Side) (θ w : K) : Prop where
  apart : i.1 ≠ j.1
  cos : Shadows (K.cos θ) (C i j)
  sin : Shadows (K.sin θ) (S i j)
  span : Shadows w (width i j)

variable {θ w : K}

lemma vista [CLogTheory] (h : i.1 ≠ j.1) : Vista i j (root i j / 2) (B i j) :=
  ⟨h, halfCos h, halfSin h, B_shadow i j⟩

lemma Vista.swap (h : Vista i j θ w) : Vista j i (-θ) w :=
  ⟨h.apart.symm, by rw [K.cos_neg, C_swap i j]; exact h.cos,
    by rw [K.sin_neg, S_swap i j]; exact h.sin.neg,
    by rw [width_swap i j]; exact h.span⟩

lemma Vista.focus (h : Vista i j θ w) (tk : Tiny k) :
    Focus (veil i) (bright i) (Kite.span i.1)
      (Pose.beta i * K.cos θ - w/2) (-K.sin θ / f0 i k)
      (spark i) (yard i.1) (az i j) (t i j) (spread i j) :=
  lock i tk (((beta_shadow i).mul h.cos).sub (h.span.div (Shadows.ofNat 2) (by norm_num)))
    h.sin.neg (neg_ne_zero.mpr (S_ne h.apart)) rfl

/-- Scalar and vector factors of the off-diagonal limit. `thump` takes
the legs in ket, bra order (opposite to row, column). -/
def gustAt (i j : Side) (d : Gen) : ℂ := az i j * sail d + t i j * yaw i d

def wheel (i j : Side) (d : Gen) : ℂ :=
  match d with
  | .tilt true => stepper i j ^ 2
  | _ => 1

def filmDrop (i j : Side) := 2 * snow (spread j i + spread i j) 0

def china (i j : Side) := (- (2 * S i j ^ 2) / width i j) * filmDrop i j

def thump (i j : Side) (r s : Gen) : ℂ :=
  ((china i j * weight i * weight j : ℝ) : ℂ) *
    (wheel i j r * gustAt i j r * conj (gustAt j i s))

lemma thump_minor_left (i j r s) : thump (minor i) j r s = 0 := by
  simp [thump, weight, minor]

lemma thump_minor_right (i j r s) : thump i (minor j) r s = 0 := by
  simp [thump, weight, minor]

namespace Pairing
open Reverse Real
variable {u v : Chamber} (h : u ≠ v)
include h

local notation "s" => S (major u) (major v)
local notation "c" => C (major u) (major v)
local notation "r" => book.tau u v
local notation "W" => width (major u) (major v)

lemma num : (r - book.T u) * (book.T u - book.T v) =
    (book.R u^2 - book.R v^2 - (book.T u - book.T v)^2)/2 := by
  have := sub_ne_zero.mpr (book_good.T_inj.ne h)
  unfold WGeo.Pattern.tau
  field_simp
  ring

lemma az_eq : az (major u) (major v) = (r - book.T u) * s := by
  have p : 0 < W := width_pos h
  have m : W^2 = (book.T u - book.T v)^2 + (book.R u + book.R v)^2 :=
    width_sq h
  change book.R u * ((book.R u + book.R v) / W) - W/2 =
    (r-book.T u) * ((book.T u - book.T v)/W)
  rw [← mul_div_assoc, ← mul_div_assoc, num h]
  field_simp
  linear_combination -m

lemma var_eq :
    spread (major u) (major v) = s ^ 2 * (meet book u v / book.ip u ^ 2) := by
  rw [spread, az_eq h, t]
  unfold scatter yard meet Plan.V Plan.fp
  change ((r-book.T u)*s)^2 * (1 / (book.g * book.ip u ^ 2)) +
    (-s / (book.ip u ^ 2 / book.R u))^2 / (1 / (book.g * book.ip u ^ 2)) = _
  have := book_good.g_pos
  have := book_good.ip_pos u
  field_simp
  ring

lemma root_eq :
    √(spread (major v) (major u) + spread (major u) (major v)) =
    |s| * (joinRoot book u v / (book.ip u * book.ip v)) := by
  have i := book_good.ip_pos u
  have j := book_good.ip_pos v
  rw [var_eq h, var_eq h.symm, S_swap (major u) (major v), neg_sq, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  congr 1
  unfold joinRoot Reverse.rad
  rw [← Real.sqrt_sq (show 0 ≤ book.ip u * book.ip v by positivity),
    ← Real.sqrt_div' _ (sq_nonneg _)]
  congr 1
  field_simp

lemma china_eq :
    (china (major u) (major v) * weight (major u) * weight (major v)) * (-s^2) =
    book.factor^2 * pairWeight book u v := by
  rw [china, filmDrop, snow, root_eq h, pairWeight]
  simp only [ne_eq, not_false_eq_true, zero_pow, OfNat.ofNat_ne_zero, mul_zero, exp_zero,
    mul_one]
  change - (2*s^2) / W * (2 * (√π * (|s| * (joinRoot book u v /
    (book.ip u * book.ip v))))⁻¹) * (book.factor * book.m u) * (book.factor * book.m v)
    * (-s^2) = book.factor^2 * (book.m u * book.m v * 4 * |s|^3 / W *
      (book.ip u * book.ip v / (√π * joinRoot book u v)))
  have : s ≠ 0 := S_ne h
  rw [← sq_abs s]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have H := mul_inv_cancel₀ (abs_ne_zero.mpr this)
  linear_combination
    book.factor^2 * book.m u * book.m v * 4 * |s|^3 * book.ip u * book.ip v *
    W⁻¹ * (joinRoot book u v)⁻¹ * (√π)⁻¹ * H

def height (u v : Chamber) : ℂ := book.R u + Complex.I * ↑(book.tau u v - book.T u)
local notation "E" => stepper (major u) (major v)

lemma advance :
    E * height u v = conj E * height v u := by
  have x : c = (book.R u + book.R v) / W := rfl
  have y : s = (book.T u - book.T v) / W := rfl
  rw [height, height, tau_swap book.toPattern v u]
  apply Complex.ext
  · simp [stepper, x, y]
    linear_combination -2 * W⁻¹ * num h
  · simp [stepper, x, y]
    ring

lemma unit : E * conj E = 1 := by
  apply Complex.ext
  · simp [stepper, C, S]
    have : 0 < W := width_pos h
    field_simp
    rw [width_sq h]
    ring
  · simp [stepper]; ring

lemma align : E^2 * height u v * conj (height v u) =
    ↑((r-book.T u)^2 + book.R u ^ 2) := by
  have a := congrArg (starRingEnd ℂ) (advance h)
  rw [map_mul, map_mul, starRingEnd_self_apply] at a
  rw [sq, mul_right_comm E E, mul_assoc, ← a,
    ← mul_assoc, mul_right_comm E, unit h, one_mul]
  apply Complex.ext <;> simp [height, sq] <;> ring

lemma gust_z : gustAt (major u) (major v) .z = s := by
  unfold gustAt sail yaw
  rw [mul_zero, zero_add, ← Complex.ofReal_mul]
  congr 1
  change (-s / book.fp u) * (-book.fp u) = _
  rw [mul_neg, div_mul_cancel₀ _ (fp_pos u).ne', neg_neg]

lemma gust_boost : gustAt (major u) (major v) .boost = ↑(r*s) := by
  rw [gustAt, sail, yaw, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, az_eq h]
  congr 1
  change _ + (-s / book.fp u) * (-book.T u * book.fp u) = _
  have := fp_pos u
  field_simp
  ring

lemma gust_tilt : gustAt (major u) (major v) (.tilt true) =
    (- (s : ℂ) * height u v) * ↑(√2)⁻¹ := by
  rw [gustAt, sail, yaw, ← Complex.ofReal_mul, az_eq h, t, height,
    show arm (major u) = book.R u from rfl,
    show rate (major u) = book.fp u from rfl]
  have e : (-s / book.fp u) * ((√2)⁻¹ * (book.R u * book.fp u)) =
      -s * book.R u * (√2)⁻¹ := by
    rw [← mul_assoc (√2)⁻¹, mul_left_comm (-s / _), div_mul_cancel₀ _ (fp_pos u).ne']
    ring
  erw [e]
  simp only [↓reduceIte]
  push_cast
  ring

/-- Real height multiplier at a list crossing. -/
def jack : Rib list → Chamber → Chamber → ℝ
  | .Z, _, _ => 1
  | .B, i, j => book.tau i j

omit h in
lemma jack_swap (q : Rib list) : jack q u v = jack q v u := by
  cases q
  · rfl
  · exact tau_swap _ _ _

lemma gust_list (q : Rib list) :
    gustAt (major u) (major v) q.gen = ↑(jack q u v * s) := by
  cases q
  · rw [jack, one_mul]; exact gust_z h
  · exact gust_boost h

lemma thump_list (q q' : Rib list) :
    thump (major u) (major v) q.gen q'.gen =
      ↑(book.factor^2 * pairWeight book u v * jack q u v * jack q' u v) := by
  rw [thump, gust_list h, gust_list h.symm, S_swap (major u) (major v),
    jack_swap (u := v), show wheel (major u) (major v) q.gen = 1 by cases q <;> rfl, one_mul,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← china_eq h]
  congr 1
  ring

lemma thump_tilt :
    thump (major u) (major v) (.tilt true) (.tilt true) =
      ↑(book.factor^2 * tiltWeight book u v) := by
  rw [thump, gust_tilt h, gust_tilt h.symm, S_swap (major u) (major v), wheel]
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  have sq2 : (↑(√2)⁻¹ : ℂ)^2 = 2⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  calc
    _ = ↑((china (major u) (major v) * weight (major u) * weight (major v)) * (-s^2)) *
        ((E^2 * height u v * conj (height v u)) * (↑(√2)⁻¹ : ℂ)^2) := by push_cast; ring
    _ = _ := by
      rw [china_eq h, align h, sq2, tiltWeight]
      push_cast
      ring

end Pairing
end Flake

/-! ## Radial crossing -/

namespace Flue

open Reverse Real

def time (i : Side) := (Fan.line i).τ

def N (i : Side) := time i ^ 2 + Pose.beta i ^ 2
def eta (i : Side) := time i ^ 2 * Pose.f i / N i
def rA (i : Side) := (time i ^ 2 - Pose.beta i ^ 2) / N i
def rB (i : Side) := (2*time i) / (Pose.f i * N i)

def D (j : Chamber) := book.T j ^ 2 + book.R j ^ 2
def A (j : Chamber) := (book.T j ^ 2 - book.R j ^ 2) / D j
def Y (j : Chamber) := (2*book.T j) / D j
def B (j : Chamber) := Y j / book.fp j

lemma D_pos (j) : 0 < D j := by
  have := book_good.R_pos j
  unfold D
  positivity

lemma Y_ne (j) : Y j ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero (book_good.T_ne j)) (D_pos j).ne'

lemma spread_eq (j) : scatter (yard j) (A j) (B j) = book.width j ^ 2 := by
  rw [Plan.width, div_pow, Real.sq_sqrt (C_pos book_good j).le]
  have := book_good.g_pos
  have := book_good.ip_pos j
  have := D_pos j
  change _ = (_ / D j ^ 2) / _
  unfold scatter yard A B Y Plan.fp
  field_simp
  ring

lemma beta_sq (i) : Shadows (Pose.beta i ^ 2) (book.R i.1 ^ 2) := by
  convert (beta_shadow i).pow 2 using 1
  unfold arm; split <;> simp

lemma N_shadow (i) : Shadows (N i) (D i.1) := ((time_shadow i.1).pow 2).add (beta_sq i)

lemma eta_shadow (i) : Shadows (eta i) (cusp book i.1 * rate i) := by
  rw [eta, mul_div_right_comm]
  exact (((time_shadow i.1).pow 2).div (N_shadow i) (D_pos _).ne').mul (f_shadow i)

lemma focus (i) :
    Focus (veil i) (bright i) (span i.1) (rA i) (rB i)
      (spark i) (yard i.1) (A i.1) (B i.1) (book.width i.1 ^ 2) := by
  rw [rB, mul_comm (Pose.f i), ← div_div, ← f0_zero]
  exact lock i .zero
    ((((time_shadow _).pow 2).sub (beta_sq i)).div (N_shadow i) (D_pos _).ne')
    (((Shadows.ofNat 2).mul (time_shadow _)).div (N_shadow i) (D_pos _).ne')
    (Y_ne _) (spread_eq _)

lemma link (u v) :
    2 * snow (book.width v ^ 2 + yard u) 0 =
      2 * book.ip u * book.ip v / (√π * airRoot book u v) := by
  have i := book_good.ip_pos u
  have j := book_good.ip_pos v
  have e : √(book.width v ^ 2 + yard u) =
      airRoot book u v / (book.ip u * book.ip v) := by
    rw [Plan.width, div_pow, Real.sq_sqrt (C_pos book_good v).le,
      ← Real.sqrt_sq (show 0 ≤ book.ip u * book.ip v by positivity), airRoot,
      ← Real.sqrt_div' _ (sq_nonneg _)]
    congr 1
    unfold yard Reverse.rad
    field_simp
  rw [snow, e]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, exp_zero, mul_one, mul_inv_rev, inv_div]
  ring

/-- Complex coefficient from the ket only. -/
def probe (i : Side) (d : Gen) := palm (yard i.1) (A i.1) (B i.1) (sail d) (yaw i d)

lemma twice_probe (i) (q : Rib list) :
    probe i q.gen + conj (probe i q.gen) =
      A i.1 * sail q.gen + B i.1 * yaw i q.gen := by
  rw [← palm_joint (yard_pos i.1).ne', ← twin_sail, Complex.conj_ofReal,
    show q.gen.twin = _ from (by cases q <;> rfl : q.gen.twin = q.gen)]
  rfl

lemma probe_z (u) : (probe (major u) .z).re = -Y u / 2 := by
  have e := congrArg Complex.re (twice_probe (major u) Rib.Z)
  simp only [Rib.gen, Complex.add_re, Complex.conj_re, sail, yaw, mul_zero, zero_add] at e
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at e
  change _ = Y u / book.fp u * (-book.fp u) at e
  rw [mul_neg, div_mul_cancel₀ _ (fp_pos _).ne'] at e
  linarith

lemma probe_boost (u) : (probe (major u) .boost).re = -1 / 2 := by
  have e := congrArg Complex.re (twice_probe (major u) Rib.B)
  simp only [Rib.gen, Complex.add_re, Complex.conj_re, sail, yaw, mul_one] at e
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at e
  change _ = A u + Y u / book.fp u * (-book.T u * book.fp u) at e
  have : A u + Y u / book.fp u * (-book.T u * book.fp u) = -1 := by
    have := fp_pos u; have := D_pos u
    unfold A Y; field_simp; unfold D; ring
  rw [this] at e
  linarith

lemma Y_cross (u) : Y u * book.cross u = 1 := by
  change (2*book.T u) / D u * (D u / (2 * book.T u)) = 1
  have := D_pos u
  have := book_good.T_ne u
  field_simp

end Flue

/-! ## Signature, summarized -/

lemma snap_mast {d : Deck} (r s : Rib d) (hv : d.b = false) (u v) :
    Shadows (bell (r.mast u) (s.mast v))
      (if u = v then snap (major u) r.gen s.gen else 0) := by
  rw [Rib.mast_pair]
  by_cases h : u = v
  · subst v; rw [ite_eq_left rfl, ite_eq_left rfl]
    have k := (snap_shadow r s hv (major u)).add (snap_shadow r s hv (minor u))
    revert k
    simp [snap, spark_minor]
  · rw [ite_eq_right h, ite_eq_right h]
    exact .zero

lemma snap_link (u) :
    snap (major u) .z .boost = Dome.link u ∧
    snap (major u) .boost .z = -Dome.link u := by
  have e : ↑(rate (major u)) * (spark (major u) : ℂ) =
      ↑book.factor * ↑(book.m u) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, spark_rate]; rfl
  simp [snap, sail, yaw, Dome.link, Dome.lag]
  linear_combination Complex.I*e

private lemma snap_self (i d) :
    snap i d d = ↑(2 * (sail d).im * yaw i d * spark i) := by
  rw [snap, Complex.conj_ofReal, mul_comm _ (sail d), ← sub_mul, ← neg_sub (sail d),
    Complex.sub_conj]
  push_cast
  linear_combination
    -(2 * (sail d).im * yaw i d * spark i) * Complex.I_sq

lemma snap_zero (u) (q : Rib list) : snap (major u) q.gen q.gen = 0 := by
  rw [snap_self]
  cases q <;> simp [Rib.gen, sail]

lemma snap_tilt (u) :
    snap (major u) (.tilt true) (.tilt true) = -(Dome.moment u : ℂ) := by
  rw [snap_self, Dome.moment, show Dome.mass u = weight (major u) from rfl, ← spark_rate,
    sail, yaw, show arm (major u) = book.R u from rfl, ← Complex.ofReal_neg]
  congr 1
  rw [ite_eq_left rfl, mul_one, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add,
    Complex.neg_im, Complex.I_im, Complex.ofReal_re]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

end Kite

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff
