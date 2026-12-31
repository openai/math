module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PoseStill

/-!
# Reach deck

Pose stability in the **first horizontal harmonic** (ADS hstable).
Concludes `Skiff.levelGap`.

* `Edge`: compute constant and unit-harmonic kernel coefficients
  and their shadows for distinct chambers, from CLog.
* Use twists from circular polarization. B is chamber boost
  (centered at its time), Z translation.
  `Flies` is our criterion for an energy test column:
  possesses a paired pole, a prescribed momentum shadow,
  and a prescribed cross-chamber boost response (twice first harmonic
  coefficient, times energy and the *same* momentum).
  Then exact Ward (`off`, `total`) plus
  Samples computes its pairing with **each** B and Z motion.
  In particular we'll use this for B motions themselves. That's all
  we need! The remaining ZZ interaction now follows by
  commuting boosts with translations (reducing to the force already
  computed in Still); see `ZZ`.
* Verify the criterion for B, both bare Pale aims, transverse tests.
  On each ruling B expands (`unfurl`, via the pole approximations
  and contrast identity) as a combination of aims (limiting combination:
  root-mass times positive direction aim), plus plume times a bounded-price
  transverse excitation.
  Thus the cross-chamber step simply uses Pale, with constants from Edge.
* Verify flight chart evident from Level. Columns: major block (two
  motions, plus silent aim on the major ruling) and minor block (both
  minor ruling aims **unaltered**, not orthogonalized against motions).
  The small residual signature coupling is computed explicitly (`pulse`).
* Bound Schur corrections: motion rows have no leading excitation
  coupling since transverse tests fly with momentum zero. Other rows
  use Pale. In particular the fast block keeps its favorable sign.

In the pole discussion, positive direction means `s=true` aim, not
signature sign (the minor ruling is reversed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Gen

-- Internal; same ambient toolkit throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair] [MastKit]
variable [WeaveTheory] [CLogTheory]

open WGeo.Prime (pose stem)
open Deck

namespace Edge

open Jib

def note (t : K) := KC.phase (-1*t)

lemma phase_sq (t) :
    KC.phase t ^ 2 = 2 * (K.cos t : KC) * KC.phase t - 1 := by
  have e : 2 * (K.cos t : KC) = KC.phase t + KC.phase (-t) := by
    apply KC.ext <;> simp [two_mul]
  rw [e, add_mul, ← KC.phase_add (-t), neg_add_cancel, KC.phase_zero, add_sub_cancel_right, sq]

lemma hit_aux (t) :
    (1 - K.cos t) • note (0-t) =
    KC.phase (1*t) - (2 : K)⁻¹ • (KC.phase (2*t) + 1) := by
  rw [note, zero_sub, neg_one_mul, neg_neg, one_mul, two_mul, KC.phase_add, ← sq, phase_sq,
    KC.smul_def, KC.smul_def]
  push_cast
  ring

lemma mean_reset {k} (hk : IntK k) (n : k ≠ 0) :
    ∫ᶻ t, KC.phase (k*t) ∂circleZ = 0 := by
  simpa [modeZ, n.symm] using modeZ_phase hk IntK.zero

lemma hit_note : hit note 0 = -(2⁻¹ : KC) := by
  have h : IntK 2 := one_add_one_eq_two (R := K) ▸ IntK.one.add .one
  unfold hit
  simp_rw [hit_aux]
  rw [integralZ_sub, integralZ_smul, integralZ_add, circleZ_const,
    mean_reset .one one_ne_zero, mean_reset h two_ne_zero]
  simp [KC.smul_def]

lemma log_note (a) : hitLog a note 0 = -KC.phase a / 2 + KC.phase a ^ 2 / 8 := by
  unfold note
  rw [hitLog_mode IntK.one.neg]
  norm_num [coefHitLog, coefClog, KC.smul_def]
  rw [two_mul a, KC.phase_add]
  ring

def skid (t r : K) :=
  (2*t*r/(t^2+r^2)) * (1 - (1 - 2*(t^2/(t^2+r^2)))/2)

lemma pairing {a b : Bowl} (no : ¬ a.Opp b) :
    2 * flatDelay plume a b note 0 + ↑(flatMean plume a b) =
      -1/4 + KC.phase (a.root b) - (K.cos (a.root b) : KC)/2 - KC.phase (a.root b)^2/4 := by
  have e := flatDelay_const plume a b (1 : KC) 0
  rw [KC.smul_def, mul_one] at e
  rw [← e, flatDelay, flatDelay, ite_eq_right no, ite_eq_right no, hit_note, log_note, log_note,
    hit_const, hitLog_const, hitLog_const, K.cos_zero, KC.phase_zero]
  simp [KC.smul_def]
  ring

lemma harmonic (x) :
    -1/4 + KC.phase x - (K.cos x : KC)/2 - KC.phase x^2/4 =
      ↑((K.cos x - K.cos x ^ 2)/2 : K) + KC.I * ↑(K.sin x * (1 - K.cos x/2) : K) := by
  have h := KC.re_add_im (KC.phase x)
  rw [KC.phase_re, KC.phase_im] at h
  rw [phase_sq, ← h]
  push_cast
  ring

def velocity (t r : K) :=
  ↑(-Toll t r - t * Toll.pull t r) + KC.I * (skid t r : KC)

lemma turn {a b : Bowl} (no : ¬ a.Opp b) :
    2 * flatDelay plume a b note 0 =
      velocity (a.τ - b.τ) (a.β + b.β) := by
  set t := a.τ - b.τ
  set r := a.β + b.β
  obtain ⟨_, cr, st⟩ := Bowl.root_spec a b
  have h : a.span b ≠ 0 := mt (Bowl.span_eq_zero a b).mp no
  have sq : t^2+r^2 = (a.span b)^2 := by
    rw [add_comm, Bowl.span, K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have eq : a.root b = 2 * (a.root b / 2) := by rw [mul_div_cancel₀ _ two_ne_zero]
  change _ = t at st
  change _ = r at cr
  have c : K.cos (a.root b) = 1 - 2*(t^2/(t^2+r^2)) := by
    rw [eq, K.cos_two_mul', sq, ← st, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  have s : K.sin (a.root b) = 2*t*r/(t^2+r^2) := by
    rw [eq, K.sin_two_mul, sq, ← st, ← cr, ← mul_assoc 2,
      mul_mul_mul_comm _ (a.span b), ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  have e := pairing no
  rw [harmonic, c, s, flatMean_eq no] at e
  rw [eq_sub_iff_add_eq.mpr e, add_sub_right_comm, ← KC.ofK_sub, velocity]
  congr 2
  change _ - Toll t r = _
  have he : t^2+r^2 ≠ 0 := sq ▸ pow_ne_zero _ h
  clear_value t r
  unfold Toll.pull
  field_simp
  ring

def sumArm (i j) := arm i + arm j

def swish (t r : ℝ) :=
  (2*t*r/(t^2+r^2)) * (1 - (1 - 2*(t^2/(t^2+r^2)))/2)

lemma swish_neg (t r) : swish (-t) r = -swish t r := by
  unfold swish; rw [neg_sq]; ring

lemma swish_bound (t r) : |swish t r| ≤ 100 := by
  have h : 0 ≤ t^2+r^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold swish
  rcases h.eq_or_lt with h | h
  · rw [← h]; norm_num
  have e : |2*t*r/(t^2+r^2)| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
    constructor <;> linarith only [sq_nonneg (t+r), sq_nonneg (t-r)]
  have e' : |t^2/(t^2+r^2)| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_mul, ← one_mul 100]
  refine mul_le_mul e ?_ (abs_nonneg _) zero_le_one
  rw [abs_le]; constructor <;> linarith only [abs_le.mp e']

/-- Real-shadow coefficients. Kinetic delay (direct). -/
def delay (i j : Side) := Pair.F (dt i.1 j.1) (sumArm i j) + Sway.offset
def pull (i j : Side) := Pair.f (dt i.1 j.1) (sumArm i j)
def bias (i j : Side) := -swish (dt i.1 j.1) (sumArm i j)

def G (i j : Side) : ℂ :=
  ↑(-delay i j - dt i.1 j.1 * pull i j) + Complex.I * (bias i j : ℂ)

def bend (i j : Chamber) := bias (major i) (major j)

lemma sumArm_comm (i j) : sumArm i j = sumArm j i := add_comm ..

lemma dt_swap (i j) : dt i j = -dt j i := (neg_sub ..).symm

lemma delay_swap (i j) : delay i j = delay j i := by
  rw [delay, delay, dt_swap, sumArm_comm, Pair.F, neg_sq]; rfl

lemma pull_swap (i j) : pull i j = -pull j i := by
  rw [pull, pull, dt_swap, sumArm_comm, Pair.f, neg_sq, Pair.f]
  ring

lemma bias_swap (i j) : bias i j = -bias j i := by
  rw [bias, bias, dt_swap, sumArm_comm, swish_neg]

lemma G_swap (i j) : conj (G i j) = G j i := by
  rw [G, G, delay_swap, dt_swap, pull_swap, neg_mul_neg, bias_swap,
    map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul_neg]

lemma bend_good : Sway.Bend bend := by
  intro i j
  refine ⟨?_, bias_swap ..⟩
  rw [bend, bias, abs_neg]
  exact swish_bound ..

lemma major_delay (i j) : delay (major i) (major j) = Sway.delay book.toPattern i j := rfl
lemma major_pull (i j) : pull (major i) (major j) = book.pull i j := rfl
lemma major_spin {i j} (h : i ≠ j) :
    G (major i) (major j) = Sway.spin book.toPattern bend i j := by
  rw [Sway.spin, ite_eq_right h]; rfl

variable {i j : Side}

lemma apart (h : i.1 ≠ j.1) {a b : Bowl}
    (ha : a.τ = pose.T i.1) (hb : b.τ = pose.T j.1) : ¬ a.Opp b :=
  fun g => (gap_cost h).ne_zero (sub_eq_zero.mpr (ha.symm.trans (g.1.trans hb)))

lemma delay_shadow (h : i.1 ≠ j.1) : Shadows (Pale.delay i j) (delay i j) := by
  rw [Pale.delay, flatDelay_const, flatMean_eq (apart (i := i) (j := j) h rfl rfl),
    smul_eq_mul, mul_one]
  exact Toll.shadow (dt_shadow _ _) ((beta_shadow i).add (beta_shadow j)) (dt_safe h _)

lemma skid_shadow {t r : K} {a b : ℝ} (ha : Shadows t a) (hb : Shadows r b)
    (ne : a^2+b^2 ≠ 0) : Shadows (skid t r) (swish a b) := by
  have d : Shadows (2 : K) 2 := .ofNat 2
  have s := (ha.pow 2).add (hb.pow 2)
  exact (((d.mul ha).mul hb).div s ne).mul (Shadows.one.sub
    ((Shadows.one.sub (d.mul ((ha.pow 2).div s ne))).div d two_ne_zero))

lemma velocity_shadow (h : i.1 ≠ j.1) :
    Shadows (velocity (pose.T j.1 - pose.T i.1) (Pose.beta j + Pose.beta i)) (G i j) := by
  have a := dt_shadow j.1 i.1
  have b := (beta_shadow j).add (beta_shadow i)
  have n := dt_safe h.symm (arm j + arm i)
  rw [G, delay_swap, dt_swap, pull_swap, neg_mul_neg, bias_swap, bias, neg_neg]
  exact ((Toll.shadow a b n).neg.sub (a.mul (Toll.pull_shadow a b n))).ofK.add
    (Shadows.I.mul (skid_shadow a b n).ofK)

lemma G_shadow (h : i.1 ≠ j.1) :
    Shadows (2*Sideband.delay plume 1 (Pale.key j 0) (Pale.key i 0)) (G i j) := by
  rw [Sideband.delay, show (fun t : K => KC.phase (-(1*t))) = note from
      funext fun t => by rw [note, neg_mul],
    turn (apart (i := j) (j := i) h.symm rfl rfl)]
  exact velocity_shadow h

def N (i j : Side) : ℂ :=
  ↑(pull i j) - Complex.I * ↑(bias i j / dt i.1 j.1 : ℝ)

lemma N_move (h : i.1 ≠ j.1) :
    dt i.1 j.1 * N i j = -(delay i j) - G i j := by
  have ne := Complex.ofReal_ne_zero.mpr (dt_ne h)
  unfold N G
  push_cast
  field_simp
  ring

lemma N_comm (i j) :
    -conj (N j i) + (pull j i + conj (N i j)) = (pull i j : ℂ) := by
  rw [N, N, pull_swap j i, bias_swap j i, dt_swap j.1 i.1, neg_div_neg_eq]
  rw [map_sub, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

lemma major_tilt (i j) :
    Sway.tilt book.toPattern bend i j = book.m i * N (major i) (major j) := by
  rw [Sway.tilt, N, major_pull]
  change _ = ↑(book.m i) * (_ - Complex.I * ↑(bend i j / Sway.dt book.toPattern i j : ℝ))
  push_cast
  ring

lemma boost_bill (i : Chamber) :
    ((-Still.tax + ∑ j ∈ Finset.univ.erase i,
      book.m j * delay (major j) (major i) : ℝ) : ℂ) =
      book.m i * Sway.spin book.toPattern bend i i := by
  rw [Still.tax_bill i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Sway.spin, ite_eq_left rfl, ← Complex.ofReal_mul]
  simp_rw [delay_swap _ (major i), major_delay]
  congr 1
  have := book_good.m_pos i
  field_simp
  ring

end Edge

/-! ## Horizontal Ward identities -/

namespace Reach
open scoped ZoomCalc.FPrice ZoomCalc.KGrow ZoomCalc.KRing

open Rib

def global := Bc.heave Zc

lemma fore : reach.fore global = roc (circ true) ∘ X := by
  funext i; rw [global, heave_fore]
  exact sub_add_cancel ..

lemma rear : reach.rear global = roc (circ false) ∘ X := by
  funext i; rw [global, heave_rear]
  exact sub_add_cancel ..

lemma pair : circ false ⬝ᵥ star (circ false) = 1 := by
  rw [star_circ, dotProduct, Fin.sum_univ_three]
  change ↑half * ↑half + KC.I * ↑(-1 : K) * ↑half * (KC.I * ↑(1 : K) * ↑half) +
    0 * 0 = 1
  kring [half_sq]

def readout (i : Side) (F : Probe) (v) :=
  vary (Transfer.listen i F) (X i) (reach.fore v i) (reach.rear v i)

variable {i j : Side} {v : pins.V}

lemma total (h : reach.Solo v j) :
    chord reach global v = readout j (field (berth.V 0)) v := by
  have a := law_roc (circ true)
  have b := law_roc (circ false)
  simp only [star_circ, Bool.not_false, Bool.not_true] at a b
  rw [h.speak _ a b fore rear, readout, Transfer.listen_eq, push_heel_field, star_circ]
  rfl

def lag (i j : Side) := pose.T i.1 - pose.T j.1

lemma off (ne : i ≠ j) (h : reach.Solo v j) :
    chord reach (Bc.oar i) v + ↑(lag i j) * chord reach (Zc.oar i) v =
      -readout j (direct 0 (X i)) v := by
  rw [Bc.cross h ne, Zc.cross h ne]
  have e := heel_pull (Xnice j) (Xnice i) (reach.fore_nice v j) (reach.rear_nice v j).ess.1
    0 (circ false) (pose.T j.1) (pose.T i.1)
  rw [star_circ, KC.smul_def] at e
  exact e

lemma commute (ne : i ≠ j) :
    readout j (direct 0 (X i)) (Zc.oar j) =
      push aft aft (direct 0 (X i)) (X j) (X j) - chord reach (Bc.oar j) (Zc.oar i) := by
  have y := motion_nice j Bc.gen
  have z := motion_nice j Bc.gen.twin
  have r : SoftZ (heel (star (circ false)) (pose.T j.1) (X j)) := by
    rw [star_circ]; exact y.ess.1
  have e := heel_commute (Xnice j) (Xnice i) pair z r 0
  rw [star_circ] at e
  rw [readout, Zc.fore, Zc.rear, Bc.paired Zc ne.symm,
    twine_symm (Xsoft i) (Xsoft j) (motion_nice _ _).ess.1 (motion_nice _ _).ess.1
      z.ess.1 y.ess.1]
  exact e

lemma ZZ (ne : i ≠ j) :
    ↑(lag i j) * chord reach (Zc.oar i) (Zc.oar j) =
      -conj (chord reach (Zc.oar j) (Bc.oar i)) +
      (-push aft aft (direct 0 (X i)) (X j) (X j) +
        conj (chord reach (Zc.oar i) (Bc.oar j))) := by
  rw [Tap.flip, Tap.flip, ← sub_neg_eq_add (-push ..), ← neg_sub', ← commute ne,
    ← off ne (Zc.solo j)]
  exact (neg_add_cancel_left ..).symm

/-! ### Sending a paired pole

`momentum`: read at one ruling (normalized by circular vector chosen in
Jets). These measurements work without taking shadows, also for
mixed estimates against transverse variations.
-/

def momentum (i : Side) (v) := -KC.I * bell (Zc.oar i) v

lemma bell_eq (i v) : bell (Zc.oar i) v = KC.I * momentum i v := by
  unfold momentum; kring

lemma sound (i v) : momentum i v =
    vary (field (flag (circ false))) (X i) (reach.fore v i) (reach.rear v i) := by
  rw [momentum, zc_row]; kring

structure Sail (j : Side) (v : pins.V) : Prop where
  solo : reach.Solo v j
  signal : Transfer.Signal j (stock j) (reach.fore v j) (reach.rear v j)

lemma lift (j) : Sail j (Bc.oar j) where
  solo := Bc.solo j
  signal := by
    rw [Bc.fore, Bc.rear]
    have e := Transfer.Signal.heel j (stock_fit j)
    rw [stock_packet] at e
    exact e

namespace Sail
variable (h : Sail j v)
include h

lemma detect {F c} (s : Transfer.Samples j F c) (p : Price 0 c) :
    Price 0.9 (readout j F v - ↑c * momentum j v) := by
  rw [sound, readout, ← stock_packet]
  exact s.beat p (stock_fit j) h.signal

lemma all :
    Price 0.9 (chord reach global v - ↑sill * momentum j v) := by
  rw [total h.solo]
  exact h.detect (Still.pot_probe j) sill_cost

def range (i j : Side) (v) :=
  chord reach (Bc.oar i) v + ↑(lag i j) * chord reach (Zc.oar i) v

lemma gap (e : i.1 ≠ j.1) :
    Price 0.9 (range i j v - -(↑(Pale.mass i * Pale.delay j i) * momentum j v)) := by
  rw [range, off (ne_of_apply_ne _ e) h.solo, ← neg_sub']
  exact (h.detect (Transfer.direct_samples e.symm)
    (by fprice [(Edge.delay_shadow e.symm).price])).neg

end Sail

/-- A good column for the Ward calculation: paired pole,
momentum normalization, and boost interaction across
chambers (actual verification later). -/
structure Flies (j : Side) (v : pins.V) (m : ℝ) : Prop extends Sail j v where
  sound : Shadows (momentum j v) (m : ℂ)
  passes (i : Side) (e : i.1 ≠ j.1) :
    Shadows (chord reach (Bc.oar i) v) (weight i * m * Edge.G i j)
  live : m ≠ 0 → j = major j.1

lemma unlag {x : KC} {y : ℂ} (e : i.1 ≠ j.1)
    (h : Shadows (↑(lag i j) * x) (↑(Jib.dt i.1 j.1) * y)) : Shadows x y := by
  have g := h.div (Jib.dt_shadow i.1 j.1).ofK
    (Complex.ofReal_ne_zero.mpr (Jib.dt_ne e))
  rwa [lag, mul_div_cancel_left₀ _ (gap_cost e).ofK.ne_zero,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Jib.dt_ne e))] at g

namespace Flies
variable {m : ℝ} (f : Flies j v m)
include f

lemma range (e : i.1 ≠ j.1) :
    Shadows (Sail.range i j v) (-(↑(weight i * m * Edge.delay i j : ℝ) : ℂ)) := by
  rw [Edge.delay_swap, mul_right_comm, Complex.ofReal_mul]
  exact ((((mass_shadow i).mul (Edge.delay_shadow e.symm)).ofK).mul f.sound).neg.keelPrice
    (f.gap e) (by norm_num)

lemma passesZ (i : Side) (e : i.1 ≠ j.1) :
    Shadows (chord reach (Zc.oar i) v) (weight i * m * Edge.N i j) := by
  apply unlag e
  have a := (f.range e).sub (f.passes i e)
  rw [Sail.range, add_sub_cancel_left] at a
  rw [mul_left_comm, Edge.N_move e]
  convert a using 1
  push_cast; ring

local notation "pattern" => book.toPattern

lemma mastZ (i : Chamber) :
    Shadows (chord reach (Zc.mast i) v)
      (book.factor * m * Sway.close (Sway.tilt pattern Edge.bend) i j.1) := by
  refine close_shadow Zc cueZc _ _ _ _ (fun k e => ?_) i
  rw [Zc.tap_mast_left, Edge.major_tilt]
  have a := (f.passesZ (major k) e).add (f.passesZ (minor k) e)
  rw [show weight (major k) = book.factor * book.m k from rfl,
    show weight (minor k) = 0 from rfl, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at a
  convert a using 1
  by_cases h : m = 0
  · simp [h]
  rw [← f.live h]
  push_cast; ring

lemma yard :
    Shadows (chord reach global v) (↑(-book.factor * Still.tax * m : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul]
  exact (Still.tax_shadow.ofK.mul f.sound).keelPrice f.all (by norm_num)

lemma fee (i : Chamber) (e : i ≠ j.1) :
    Shadows (chord reach (Bc.mast i) v +
      ↑(pose.T i - pose.T j.1) * chord reach (Zc.mast i) v)
      ((-(book.factor * m * (book.m i * Edge.delay (major i) (major j.1))) : ℝ) : ℂ) := by
  rw [Bc.tap_mast_left, Zc.tap_mast_left, mul_add, add_add_add_comm]
  have a := (f.range (i := major i) e).add (f.range (i := minor i) e)
  rw [show weight (major i) = book.factor * book.m i from rfl,
    show weight (minor i) = 0 from rfl, zero_mul, zero_mul, Complex.ofReal_zero,
    neg_zero, add_zero] at a
  refine (show (-(book.factor * m * (book.m i * Edge.delay (major i) (major j.1))) : ℝ)
    = -(book.factor * book.m i * m * Edge.delay (major i) j) from ?_).symm ▸ ?_
  · by_cases h : m = 0
    · simp [h]
    rw [← f.live h]
    ring
  · rw [Complex.ofReal_neg]; exact a

lemma mastB (i : Chamber) :
    Shadows (chord reach (Bc.mast i) v)
      (book.factor * m * (book.m i * Sway.spin pattern Edge.bend i j.1)) := by
  by_cases h : i = j.1
  · rw [h, Bc.moor Zc cueZc, ← Edge.boost_bill]
    have a := f.yard.sub (Shadows.sum (s := Finset.univ.erase j.1)
      (fun k e => f.fee k (Finset.mem_erase.mp e).1))
    rw [← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Complex.ofReal_sub] at a
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_add, ← sub_neg_eq_add,
      show book.factor * m * -Still.tax = -book.factor * Still.tax * m by ring]
    exact a
  · rw [Bc.tap_mast_left, ← Edge.major_spin h]
    have a := (f.passes (major i) h).add (f.passes (minor i) h)
    rw [show weight (major i) = book.factor * book.m i from rfl,
      show weight (minor i) = 0 from rfl, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at a
    convert a using 1
    by_cases z : m = 0
    · simp [z]
    rw [← f.live z]
    push_cast; ring

lemma silent (q : Rib reach) (i) (h : m = 0) : Shadows (chord reach (q.mast i) v) 0 := by
  cases q
  · simpa [h] using f.mastZ i
  · simpa [h] using f.mastB i

end Flies

def Riding := ∀ j, Flies j (Bc.oar j) (weight j)

namespace Riding

variable (r : Riding)
include r

lemma zz_oar (e : i.1 ≠ j.1) :
    Shadows (chord reach (Zc.oar i) (Zc.oar j))
      ((weight i * weight j * Edge.pull i j / Jib.dt i.1 j.1 : ℝ) : ℂ) := by
  apply unlag e
  rw [ZZ (ne_of_apply_ne _ e), ← Complex.ofReal_mul, mul_div_cancel₀ _ (Jib.dt_ne e)]
  have h := ((r i).passesZ j e.symm).conj.neg.add
    ((Jib.force_shadow e.symm).neg.add ((r j).passesZ i e).conj)
  convert h using 1
  rw [show Pair.f _ (arm j + arm i) = Edge.pull j i from rfl]
  push_cast
  simp only [map_mul, Complex.conj_ofReal]
  rw [← Edge.N_comm i j]
  ring

local notation "pattern" => book.toPattern

lemma zz (i j : Chamber) :
    Shadows (chord reach (Zc.mast i) (Zc.mast j))
      ((book.factor : ℂ)^2 * Sway.close (Sway.stiffness pattern) i j) := by
  refine close_real Zc cueZc _ _ _ _ (fun k e => ?_) i
  have h := ((r.zz_oar (i := major k) (j := major j) e).add
    (r.zz_oar (i := major k) (j := minor j) e)).add
    ((r.zz_oar (i := minor k) (j := major j) e).add
      (r.zz_oar (i := minor k) (j := minor j) e))
  have z (i) : weight (minor i) = 0 := rfl
  have y (i) : weight (major i) = book.factor * book.m i := rfl
  simp only [z, y, zero_mul, mul_zero, zero_div, Complex.ofReal_zero, add_zero,
    Edge.major_pull, show ∀ i, (major i).1 = i from fun _ => rfl] at h
  rw [Zc.tap_mast_left, Zc.tap_mast_right, Zc.tap_mast_right,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  convert h using 2
  unfold Sway.stiffness Jib.dt
  ring

end Riding

def ratio (i) := (load i)⁻¹
lemma ratio_shadow (i) : Shadows (ratio i) (book.m i)⁻¹ :=
  (load_shadow i).inv (book_good.m_pos i).ne'
@[scoped fprice] lemma ratio_cost (i) : Price 0 (ratio i) := (ratio_shadow i).price

open Sum (inl inr)

def mast : Dome.Strut → pins.V :=
  Sum.elim Zc.mast fun i => ratio i • Bc.mast i

lemma Flies.silent_mast (h : Flies j v 0) (k) : Shadows (chord reach (mast k) v) 0 := by
  rcases k with i|i
  · exact h.silent Zc i rfl
  · rw [mast, Sum.elim_inr, Tap.kL]
    simpa only [mul_zero] using (ratio_shadow i).ofK.mul (h.silent Bc i rfl)

lemma Riding.energy (r : Riding) (i j) :
    Shadows (chord reach (mast i) (mast j)) (Vane.cut (Vane.plane Edge.bend) i j) := by
  have z (j) : weight (minor j) = 0 := rfl
  have y (j) : weight (major j) = book.factor * book.m j := rfl
  apply cut_shadow
  · exact r.zz
  · intro i j
    rw [mast, Sum.elim_inl, Sum.elim_inr, Tap.kR, Bc.tap_mast_right]
    have g := (ratio_shadow j).ofK.mul (((r (major j)).mastZ i).add ((r (minor j)).mastZ i))
    rw [z, y, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      show (major j).1 = j from rfl] at g
    convert g using 1
    dsimp only [Vane.plane, Sway.planeBow]
    push_cast
    have := Complex.ofReal_ne_zero.mpr (book_good.m_pos j).ne'
    field_simp
  · intro i j
    rw [mast, Sum.elim_inr, Sum.elim_inr, Tap.kL, Tap.kR, Bc.tap_mast_right]
    have g := (ratio_shadow i).ofK.mul ((ratio_shadow j).ofK.mul
      (((r (major j)).mastB i).add ((r (minor j)).mastB i)))
    rw [z, y, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      show (major j).1 = j from rfl] at g
    convert g using 1
    dsimp only [Vane.plane, Sway.planeBow]
    push_cast
    have ne (i) := Complex.ofReal_ne_zero.mpr (book_good.m_pos i).ne'
    field_simp [ne i, ne j]

/-! ### Anchoring to the pole

Subtract a multiple of the V aim (`anchor`). The leftover `slack`
has price pitch for B and price zero for Z, with crucial extra
2*pitch saving in its R coordinate (`slack_ip`). Thus we can
predict the signature measurement on an aim (`call`). For B
we finish the projection to transverse by paying two tiny
`due` coefficients, hence `unfurl`.
-/

open Pale (aim)

def a (i) := plume / (2 * (Pose.f i).sqrt)
def b (i) := a i * (2 * g i 0 / plank)
def gamma (i) := gain i * (Pose.f i).sqrt

@[scoped fprice] lemma a_cost (i) : ExactPrice pitch (a i) := by
  unfold a; fprice
  exact mul_ne_zero two_ne_zero (root_f_cost i).ne_zero

@[scoped fprice] lemma b_cost (i) : ExactPrice (-pitch) (b i) := by
  rw [b, g_zero]; fprice
  exact plank_cost.ne_zero

@[scoped fprice] lemma gamma_cost (i) : ExactPrice 0 (gamma i) := by
  unfold gamma; fprice

def root (i) := (weight i).sqrt

lemma root_sq (i) : root i ^ 2 = weight i := Real.sq_sqrt (weight_nonneg i)

lemma root_shadow (i) : Shadows (Pale.mass i).sqrt (root i) :=
  (mass_shadow i).sqrt

lemma gamma_shadow (i) : Shadows (gamma i) (root i) :=
  (root_shadow i).keelPrice (gain_root i) pitch_pos

lemma aim_eq (i s) :
    aim i s = (shade s * a i) • reach.R i + b i • reach.P i := by
  rw [aim, smul_add, smul_smul, smul_smul, mul_comm _ (shade s)]
  rfl

@[scoped fprice] lemma aim_cost (i s) : Price (-pitch) (aim i s) := by
  rw [aim_eq]; fprice

lemma cast_aim (i s) :
    reach.Cast i (aim i s)
      ((shade s * a i) • half • Pale.seed i + b i • half • Pale.seed i)
      ((shade s * a i) • half • Pale.seed i + b i • (-half) • Pale.seed i) := by
  rw [aim_eq, neg_smul]
  exact ((reach.cast_R i).ksmul _).add ((reach.cast_P i).ksmul _)

section
variable (q : Rib reach) (i : Side)

def anchor := (q.gen.pole i / (half : KC)) * ↑(gamma i)

@[scoped fprice] lemma anchor_cost : Price 0 (anchor q i) := by
  unfold anchor; fprice

lemma splice :
    anchor q i * ↑(a i) = ↑half * (↑plume * (q.gen.pole i * ↑q.gen.step) * ↑(gain i)) := by
  rw [anchor, gamma, a, q.step, show reach.k = 1 from rfl]
  push_cast
  have := half_cost.ofK.ne_zero
  have := (root_f_cost i).ofK.ne_zero
  field_simp
  kring [half_sq]

lemma cut :
    anchor q i * ↑(b i) = q.lead i := by
  rw [b, g, mul_left_comm (2 : K), mul_div_cancel_left₀ _ plank_cost.ne_zero,
    KC.ofK_mul, ← mul_assoc, splice, q.step, show reach.k = 1 from rfl,
    Rib.lead, eq_div_iff half_cost.ofK.ne_zero]
  kring [half_sq]

def slack := q.oar i - anchor q i • aim i true

@[scoped fprice] lemma slack_cost : Price (pitch - q.gen.loss) (slack q i) := by
  rw [slack, q.wake_oar, aim_eq, smul_add, Pins.V.ksmul _ (b i), smul_smul _ _ (reach.P i),
    cut, add_sub_add_right_eq_sub]
  fprice [q.wake_cost i] with [q.gen.loss_range.1]

lemma slack_ip :
    Price (3 * pitch - q.gen.loss) ((reach.R i).ip (slack q i)) := by
  rw [slack, aim_eq, show shade true = 1 from rfl, one_mul, Pins.V.ip_sub,
    Pins.V.ip_smul, Pins.V.ip_add, Pins.V.ip_ksmul, Pins.V.ip_ksmul,
    R_P, R_R, ite_eq_left rfl, mul_one, mul_zero, add_zero, splice]
  exact q.R_contrast i

lemma announce (s) :
    Price (2 * pitch - q.gen.loss) (bell (aim i s) (slack q i)) := by
  rw [aim_eq, Tap.addL, Tap.kL, Tap.kL, bell_R, bell_P]
  fprice [slack_ip q i]

end

lemma aim_icon (i j s t) : bell (aim i s) (aim j t) = ↑(Pale.icon i j s t) := by
  rw [bell_def, Pale.Theory.aim_icon]

lemma B_anchor (i) : anchor Bc i = ↑(gamma i) := by
  change ((half : KC) * ↑(1 : K) / _ * _) = _
  rw [KC.ofK_one, mul_one, div_self half_cost.ofK.ne_zero, one_mul]

lemma call (q : Rib reach) (i s) :
    Price pitch (bell (q.oar i) (aim i s) -
      if s then conj (anchor q i) * ↑(Pose.beta i) else 0) := by
  have h : Price pitch (bell (slack q i) (aim i s)) := by
    rw [← Tap.flip]
    fprice [announce q i s] with [q.gen.loss_range.2]
  rw [slack, Tap.subL, Tap.sL, aim_icon, Pale.icon] at h
  cases s <;> simpa [shade] using h

lemma Z_call (i s) :
    Price pitch (bell (Zc.oar i) (aim i s) -
      KC.I * (if s then (gamma i : KC) else 0)) := by
  rw [mul_ite, mul_zero, ← show conj (anchor Zc i) * ↑(Pose.beta i) = KC.I * (gamma i : KC) by
    unfold anchor Rib.gen Gen.pole
    push_cast
    simp
    have := half_cost.ofK.ne_zero
    have := (beta_cost i).ofK.ne_zero
    field_simp]
  exact call Zc i s

lemma B_call (i s) :
    Price pitch (bell (Bc.oar i) (aim i s) -
      (if s then (gamma i : KC) else 0) * ↑(Pose.beta i)) := by
  rw [ite_mul, zero_mul]
  simpa [B_anchor] using call Bc i s

lemma clear {v : pins.V} (h : reach.Solo v i) (e : ∀ s, bell (aim i s) v = 0) :
    reach.Free v := by
  have f (s) := e s
  simp only [aim_eq, Tap.addL, Tap.kL, bell_R, bell_P] at f
  have p := f true
  have n := f false
  simp [shade] at p n
  apply h.free_iff.mpr
  constructor
  · apply (mul_eq_zero.mp _).resolve_left (b_cost i).ofK.ne_zero
    linear_combination (p+n)/2
  · apply (mul_eq_zero.mp _).resolve_left (a_cost i).ofK.ne_zero
    linear_combination (p-n)/2

section
variable (i : Side)

def due (s) :=
  bell (aim i s) (slack Bc i) / ((shade s * Pose.beta i : K) : KC)

@[scoped fprice] lemma due_cost (s) : Price (2*pitch) (due i s) := by
  have h := announce Bc i s
  rw [show Bc.gen.loss = 0 from rfl, sub_zero] at h
  unfold due; fprice [h]

lemma charge (s t) :
    bell (aim i s) (due i t • aim i t) =
      if s = t then bell (aim i s) (slack Bc i) else 0 := by
  rw [Tap.sR, aim_icon, Pale.icon]
  simp only [true_and]
  split
  · subst t; rw [due, div_mul_cancel₀]
    rw [KC.ofK_mul]
    exact mul_ne_zero (shade_cost s).ofK.ne_zero (beta_cost i).ofK.ne_zero
  · simp

lemma unfurl :
    ∃ (α δ : KC) (v : pins.V), Shadows α (root i : ℂ) ∧ Shadows δ 0 ∧
      reach.Float i v ∧ Bc.oar i = α • aim i true + δ • aim i false + plume • v := by
  let v := plume⁻¹ • (slack Bc i - due i true • aim i true - due i false • aim i false)
  have sh (s) : Shadows (due i s) 0 := High.shadows (by fprice)
  have cast := ((((Bc.cast i).sub ((cast_aim i true).smul (anchor Bc i))).sub
    ((cast_aim i true).smul (due i true))).sub ((cast_aim i false).smul (due i false))).ksmul
      (plume⁻¹)
  refine ⟨anchor Bc i + due i true, due i false, v, ?_, sh _, ⟨cast.solo, cast.thin, ?_, ?_⟩, ?_⟩
  · rw [B_anchor]; simpa only [add_zero] using (gamma_shadow i).ofK.add (sh true)
  · have h := slack_cost Bc i
    rw [show Bc.gen.loss = 0 from rfl, sub_zero] at h
    unfold v; fprice [h]
  · apply clear (show reach.Solo v i from cast.solo)
    intro s
    unfold v
    rw [Tap.kR, Tap.subR, Tap.subR, charge, charge]
    cases s <;> simp
  · unfold v slack
    rw [smul_inv_smul₀ plume_cost.ne_zero, add_smul]
    abel

end

lemma float_sail (h : reach.Float i v) : Sail i (plume • v) := by
  refine ⟨h.solo.ksmul _, ?_⟩
  obtain ⟨x, y, c, l, r⟩ := h.profiles
  rw [fore_ksmul, rear_ksmul, c.fore, c.rear]
  exact Transfer.Signal.basic _ _ l r

lemma aim_sail (i s) : Sail i (aim i s) := by
  have c := cast_aim i s
  refine ⟨c.solo, ?_⟩
  rw [c.fore, c.rear]
  let w := plume⁻¹ • (shade s * a i) • half • Pale.seed i
  let t := plume⁻¹ * (b i * (half * (gain i)⁻¹))
  have p : Sideband.Fit w := by
    unfold w; rw [smul_smul, smul_smul]
    exact ⟨(seed_band i).const_smul (plume⁻¹ * (shade s * a i) * half), by fprice⟩
  have e : ↑(t * plank) * ↑(plank⁻¹) = (t : KC) := by
    rw [← KC.ofK_mul, mul_inv_cancel_right₀ plank_cost.ne_zero]
  have z : plume • (t : KC) • stock i = b i • half • Pale.seed i := by
    rw [show (t : KC) • stock i = t • stock i from
      funext fun y => (KC.smul_def ..).symm,
      seed_eq]
    unfold t
    rw [← smul_smul, smul_inv_smul₀ plume_cost.ne_zero, ← smul_smul, ← smul_smul]
  have ww : plume • w = (shade s * a i) • half • Pale.seed i :=
    smul_inv_smul₀ plume_cost.ne_zero _
  refine ⟨↑(t * plank), w, w, by unfold t; fprice, p, p, ?_, ?_⟩
  · rw [packet, ← ray_ksmul, e, smul_add, ww, z]; rfl
  · rw [packet, ← ray_ksmul, KC.conj_ofK, neg_mul, e, smul_add, ww, neg_smul, neg_smul,
      smul_neg, smul_neg, z]; rfl

/-- Label by momentum; promote across a row. -/
def flag (i : Side) (s : Bool) := if s then root i else 0

lemma extendR (t : Tap) (v : pins.V) (i : Side) (x : ℂ)
    (a : ∀ s, Shadows (t.tone v (aim i s)) (x * flag i s))
    (f : ∀ y, reach.Float i y → Shadows (t.tone v (plume • y)) 0) :
    Shadows (t.tone v (Bc.oar i)) (x * weight i) := by
  obtain ⟨_, _, _, e, g, h, u⟩ := unfurl i
  rw [u, Tap.addR, Tap.addR, Tap.sR, Tap.sR]
  have p := ((e.mul (a true)).add (g.mul (a false))).add (f _ h)
  rw [zero_mul, add_zero, add_zero, mul_left_comm, show flag i true = root i from rfl,
    ← sq, ← Complex.ofReal_pow, root_sq] at p
  exact p

lemma extendL (t : Tap) (v : pins.V) (i : Side) (x : ℂ)
    (a : ∀ s, Shadows (t.tone (aim i s) v) (flag i s * x))
    (f : ∀ y, reach.Float i y → Shadows (t.tone (plume • y) v) 0) :
    Shadows (t.tone (Bc.oar i) v) (weight i * x) := by
  obtain ⟨_, _, _, e, g, h, u⟩ := unfurl i
  rw [u, Tap.addL, Tap.addL, Tap.sL, Tap.sL]
  have p := ((e.conj.mul (a true)).add (g.conj.mul (a false))).add (f _ h)
  rw [map_zero, zero_mul, add_zero, add_zero, Complex.conj_ofReal, ← mul_assoc,
    show flag i true = root i from rfl, ← sq, ← Complex.ofReal_pow, root_sq] at p
  exact p

lemma gamma_flag (i) (s : Bool) :
    Shadows (if s then (gamma i : KC) else 0) (flag i s : ℂ) := by
  unfold flag
  split
  · exact (gamma_shadow _).ofK
  · rw [Complex.ofReal_zero]; exact .zero

lemma bell_aim (i s) : Shadows (bell (Zc.oar i) (aim i s)) (Complex.I * flag i s) :=
  (Shadows.I.mul (gamma_flag ..)).keelPrice (Z_call ..) pitch_pos

lemma bell_float (q : Rib reach) (i : Side) (h : reach.Float j v) :
    Shadows (bell (q.oar i) (plume • v)) 0 := by
  rw [Tap.kR, q.wake_oar, Tap.addL, Tap.sL, bell_P, R, (h.free i).1, mul_zero, add_zero]
  exact High.shadows (by fprice [q.wake_cost i, h.price] with [q.gen.loss_range.2])

lemma bell_ZB (i) : Shadows (bell (Zc.oar i) (Bc.oar i)) (Complex.I * weight i) :=
  extendR _ _ _ _ (bell_aim i) (fun _ h => bell_float _ _ h)

lemma bell_BB (i) : Shadows (bell (Bc.oar i) (Bc.oar i)) ((arm i : ℂ) * weight i) := by
  refine extendR _ _ _ _ (fun s => ?_) (fun _ h => bell_float _ _ h)
  rw [mul_comm]
  exact ((gamma_flag i s).mul (beta_shadow i).ofK).keelPrice (B_call ..) pitch_pos

lemma heard (m : ℝ) (h : Shadows (bell (Zc.oar i) v) (Complex.I * m)) :
    Shadows (momentum i v) (m : ℂ) := by
  have a := Shadows.I.neg.mul h
  rw [← mul_assoc, neg_mul Complex.I, Complex.I_mul_I, neg_neg, one_mul] at a
  exact a

lemma reach_chord (v w) : chord reach v w = plank⁻¹ • v.ip (H 0 1 true w) := by
  rw [chord_def, KC.smul_def, KC.ofK_inv]; rfl

lemma reach_pass (v w) :
    chord reach v (plume • w) = plume⁻¹ • v.ip (H 0 1 true w) := by
  rw [Tap.kR, reach_chord, KC.smul_def, KC.smul_def, ← mul_assoc, ← KC.ofK_mul,
    plank, show plume * (plume ^ 2)⁻¹ = plume⁻¹ by have := plume_cost.ne_zero; field_simp]

lemma cross_aim (ne : i.1 ≠ j.1) (s t) :
    Shadows (chord reach (aim i s) (aim j t)) (flag i s * (flag j t * Edge.G i j)) := by
  rw [reach_chord]
  by_cases h : s = false ∨ t = false
  · obtain ⟨_, _, bend⟩ := Pale.Theory.aim_bend
    have g := bend.tiny i j s t (ne_of_apply_ne Prod.fst ne) h
    rw [Pale.resid, Pale.icon, ite_eq_right (fun h => ne (congrArg _ h.1)),
      ite_eq_right (ne_of_apply_ne _ ne), zero_mul, add_zero, KC.ofK_zero, sub_zero] at g
    have e : flag i s * (flag j t * Edge.G i j) = 0 := by
      rcases h with rfl | rfl <;> simp [flag]
    rw [e]; exact (g.high (by norm_num)).shadows
  · simp only [not_or, Bool.not_eq_false] at h
    rw [h.1, h.2]
    have e := Pale.Theory.straddle i j ne
    rw [KC.smul_def _ (Sideband.delay ..), K.sqrt_mul (mass_pos i).le] at e
    push_cast at e
    rw [mul_comm (2 : KC), mul_assoc, mul_assoc] at e
    exact ((root_shadow i).ofK.mul ((root_shadow j).ofK.mul (Edge.G_shadow ne))).keelPrice
      e (by norm_num)

lemma here (h : reach.Float j v) : Pale.Here1 v j.1 := fun _ ne =>
  h.solo _ (ne_of_apply_ne _ ne)

lemma float_aim (h : reach.Float j v) (ne : i.1 ≠ j.1) (s) :
    Shadows (chord reach (aim i s) (plume • v)) 0 := by
  rw [reach_pass]
  exact (((Pale.Theory.straddle_trans _ _ ne _ h.thin h.price (here h) h.free).1
    i rfl s).high (by norm_num)).shadows

lemma float_cross (h : reach.Float j v) (ne : i.1 ≠ j.1) {w} (g : reach.Float i w) :
    Shadows (chord reach (plume • w) (plume • v)) 0 := by
  rw [Tap.kL, reach_pass, KC.smul_def, KC.ofK_inv, mul_inv_cancel_left₀ plume_cost.ofK.ne_zero]
  exact (((Pale.Theory.straddle_trans _ _ ne _ h.thin h.price (here h) h.free).2
    _ g.thin g.price (here g)).high (by norm_num)).shadows

lemma flies_float (h : reach.Float j v) : Flies j (plume • v) 0 where
  toSail := float_sail h
  sound := heard _ (by rw [Complex.ofReal_zero, mul_zero]; exact bell_float _ _ h)
  passes i ne := by
    rw [mul_assoc]
    refine extendL _ _ _ _ (fun s => ?_) (fun _ => float_cross h ne)
    rw [Complex.ofReal_zero, zero_mul, mul_zero]
    exact float_aim h ne s
  live h := (h rfl).elim

lemma quiet (j t) : flag (minor j) t = 0 := by simp [flag, root, weight, minor]

lemma flies_aim (j t) : Flies j (aim j t) (flag j t) where
  toSail := aim_sail ..
  sound := heard _ (bell_aim ..)
  passes i ne := by
    rw [mul_assoc]
    refine extendL _ _ _ _ (fun s => cross_aim ne ..) (fun _ h => ?_)
    rw [← Tap.flip]
    simpa only [map_zero] using (float_aim h ne.symm t).conj
  live ne := by
    rcases j with ⟨j, _|_⟩
    · rfl
    · exact (ne (quiet j t)).elim

theorem riding : Riding := by
  intro j
  refine ⟨lift j, heard _ (bell_ZB _), fun i ne => ?_, fun ne => ?_⟩
  · rw [mul_right_comm]
    refine extendR _ _ _ _ (fun t => ?_) (fun _ h => ?_)
    · rw [mul_right_comm]
      exact (flies_aim ..).passes _ ne
    · simpa only [Complex.ofReal_zero, mul_zero, zero_mul] using (flies_float h).passes i ne
  · rcases j with ⟨j, _|_⟩
    · rfl
    · exact (ne rfl).elim

/-! ## Completing the chart -/

open Vane (Top LowPair)

def sail (j) := aim (major j) false

def bow : Top → pins.V := Sum.elim mast sail

def port : LowPair → Chamber := Sum.elim id id
def starboard : LowPair → Bool := Sum.elim (fun _ => true) (fun _ => false)
def stern (j) := aim (minor (port j)) (starboard j)

def chart : Top ⊕ LowPair → pins.V := Sum.elim bow stern

lemma sail_flies (i) : Flies (major i) (sail i) 0 := flies_aim (major i) false

lemma stern_flies (i) : Flies (minor (port i)) (stern i) 0 := by
  have f := flies_aim (minor (port i)) (starboard i)
  rw [quiet] at f
  exact f

lemma zb_sig (i j : Chamber) :
    Shadows (bell (mast (inl i)) (mast (inr j)))
      ((book.factor : ℂ) * if i = j then Complex.I else 0) := by
  simp only [mast, Sum.elim_inl, Sum.elim_inr]
  rw [Tap.kR, mast_pair]
  split
  · have g := (ratio_shadow j).ofK.mul ((bell_ZB (major j)).add (bell_ZB (minor j)))
    rw [show weight (minor j) = 0 from rfl, Complex.ofReal_zero, mul_zero, add_zero,
      show weight (major j) = book.factor * book.m j from rfl] at g
    convert g using 1
    push_cast
    have := Complex.ofReal_ne_zero.mpr (book_good.m_pos j).ne'
    field_simp
  · rw [mul_zero, mul_zero]; exact .zero

lemma mast_sig (i j) :
    Shadows (bell (mast i) (mast j)) (Vane.cardan (Vane.plane Edge.bend) i j) := by
  rw [Vane.cardan, Matrix.smul_apply, smul_eq_mul]
  rcases i with i|i <;> rcases j with j|j
  · rw [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, mast,
      Sum.elim_inl, Sum.elim_inl, mast_pair, zc_null, zc_null, add_zero, ite_self]
    exact .zero
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply]
    exact zb_sig ..
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply, ← Tap.flip]
    have g := (zb_sig j i).conj
    rw [map_mul, Complex.conj_ofReal, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_I] at g
    simpa only [eq_comm] using g
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, mast, Sum.elim_inr, Sum.elim_inr,
      Tap.kL, Tap.kR, mast_pair]
    split
    · subst j
      have g := (ratio_shadow i).ofK.mul ((ratio_shadow i).ofK.mul
        ((bell_BB (major i)).add (bell_BB (minor i))))
      rw [show weight (minor i) = 0 from rfl, Complex.ofReal_zero, mul_zero, add_zero,
        show weight (major i) = book.factor * book.m i from rfl,
        show arm (major i) = book.R i from rfl] at g
      convert g using 1
      dsimp only [Vane.plane, Sway.planeBow]
      push_cast
      have := Complex.ofReal_ne_zero.mpr (book_good.m_pos i).ne'
      field_simp
    · rw [mul_zero, mul_zero, mul_zero]
      exact .zero

lemma bell_quiet (i j) : Shadows (bell (mast i) (aim j false)) 0 := by
  have m (q : Rib reach) (k) : Shadows (bell (q.mast k) (aim j false)) 0 := by
    rw [mast_bell _ (cast_aim ..).solo]
    split
    · exact Shadows.zero.keelPrice (call q j false) pitch_pos
    · exact .zero
  rcases i with i|i
  · exact m _ _
  · rw [mast, Sum.elim_inr, Tap.kL]
    simpa only [mul_zero] using (ratio_shadow i).ofK.mul (m Bc i)

lemma icon_sail (i j) :
    Pale.icon (major i) (major j) false false = if i = j then -Pose.R i else 0 := by
  simp [Pale.icon, shade, major, Pose.beta]

lemma icon_across (i j t) :
    Pale.icon (major i) (minor j) false t = 0 := by
  simp [Pale.icon, major, minor]

lemma bow_sig (i j) :
    Shadows (bell (bow i) (bow j)) (Vane.planeSig Edge.bend i j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact mast_sig ..
  · exact bell_quiet _ (major j)
  · rw [← Tap.flip, Vane.planeSig, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    simpa only [map_zero, bow, Sum.elim_inr, Sum.elim_inl, sail] using (bell_quiet j (major i)).conj
  · rw [Vane.planeSig, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, bow,
      Sum.elim_inr, Sum.elim_inr, sail, sail, aim_icon, icon_sail]
    split
    · exact (R_shadow i).neg.ofK
    · rw [KC.ofK_zero]; exact .zero

def wrench (i) := (buoy i).sqrt

lemma ticking (i) (s : Bool) :
    Shadows ((tick : KC) * if s then ↑(gamma (minor i)) else 0)
      (if s then (wrench i : ℂ) else 0) := by
  split
  · rw [← KC.ofK_mul]
    apply Shadows.ofK
    refine (buoy_root i).keelPrice ?_ pitch_pos
    rw [← mul_sub, gamma]; fprice [gain_root (minor i)]
  · rw [mul_zero]; exact .zero

lemma Z_pulse (i j) (s : Bool) :
    Shadows (↑tick * bell (Zc.mast i) (aim (minor j) s))
      (if i = j then Complex.I * (if s then (wrench i : ℂ) else 0) else 0) := by
  rw [mast_bell _ (cast_aim ..).solo, show (minor j).1 = j from rfl]
  split
  · subst j
    refine (Shadows.I.mul (ticking i s)).keelPrice ?_ pitch_pos
    rw [mul_left_comm KC.I, ← mul_sub]
    fprice [Z_call (minor i) s]
  · rw [mul_zero]; exact .zero

lemma B_pulse (i j) (s : Bool) :
    Shadows (↑tick * bell (mast (inr i)) (aim (minor j) s))
      (if i = j then -(Vane.turnRadius i : ℂ) * (if s then (wrench i : ℂ) else 0) else 0) := by
  rw [mast, Sum.elim_inr, Tap.kL, mul_left_comm,
    mast_bell _ (cast_aim ..).solo, show (minor j).1 = j from rfl]
  split
  · subst j
    rw [show -(Vane.turnRadius i : ℂ) = ↑((book.m i)⁻¹ : ℝ) * ↑(-book.R i : ℝ) by
        unfold Vane.turnRadius; push_cast; ring,
      mul_assoc, mul_comm (↑(-book.R i : ℝ) : ℂ)]
    apply (ratio_shadow i).ofK.mul
    refine ((ticking i s).mul (beta_shadow (minor i)).ofK).keelPrice ?_ pitch_pos
    rw [mul_assoc, ← mul_sub]
    fprice [B_call (minor i) s]
  · rw [mul_zero, mul_zero]; exact .zero

lemma pulse (i j) :
    Shadows (↑tick * bell (bow i) (stern j)) (Vane.stroke wrench i j) := by
  rcases i with (i|i)|i
  · rcases j with j|j
    · exact Z_pulse i j true
    · have h := Z_pulse i j false; simp at h; exact h
  · rcases j with j|j
    · exact B_pulse i j true
    · have h := B_pulse i j false; simp at h; exact h
  · rw [bow, Sum.elim_inr, sail, stern, aim_icon, icon_across, KC.ofK_zero, mul_zero]
    exact .zero

lemma dial (i j) : bell (stern i) (stern j) = Matrix.diagonal Vane.dial i j := by
  rw [stern, stern, aim_icon, Matrix.diagonal_apply]
  cases i <;> cases j <;>
    simp [port, starboard, Pale.icon, minor, Pose.beta, Pose.R, Vane.dial, shade] <;> split <;> simp

/-! ### Lower order energy and flight shape

In the major block all that's left is the (real diagonal)
phase speed. On the minor block the strong positive
rank-one correction from the opposite interaction must
still be retained; the speed comes with the *signature*.
-/

def speed (i : Chamber) := -book.R i * (book.factor * book.wind i)

section
variable {w κ : Side → K} (h : Pale.Bend w κ)
include h

lemma drifting : Drifting w := h.speed

lemma sail_resid (i j) : Shadows (Pale.resid w κ (major i) (major j) false false) 0 := by
  have ne : major i ≠ Pale.other (major j) := ne_of_apply_ne Prod.snd (by intro e; cases e)
  exact ((h.tiny _ _ _ _ ne (.inl rfl)).high (by norm_num)).shadows

lemma major_slow (i) : Shadows (κ (major i)) 0 := by
  apply KStrict.keelVanish (b := haze)
  have a := h.scale (major i)
  rw [show Pale.other (major i) = minor i from rfl] at a
  kgrow [a, minor_price i]

lemma sail_energy (i j) :
    Shadows (chord reach (sail i) (sail j)) (if i = j then (speed i : ℂ) else 0) := by
  have g := sail_resid h i j
  rw [Pale.resid, ← reach_chord, icon_sail] at g
  refine Shadows.keelSub ?_ g
  split
  · subst j
    rw [ite_eq_left rfl, speed]
    simpa only [add_zero] using
      (((R_shadow i).neg.mul ((drifting h).major_step i)).add (major_slow h i)).ofK
  · rename_i ne
    rw [ite_eq_right (ne_of_apply_ne Prod.fst ne), zero_mul, add_zero, KC.ofK_zero]
    exact .zero

lemma bow_energy (i j) :
    Shadows (chord reach (bow i) (bow j)) (Vane.planeEnergy Edge.bend speed i j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact riding.energy ..
  · exact (sail_flies j).silent_mast _
  · rw [← Tap.flip, Vane.planeEnergy, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      ← map_zero (starRingEnd ℂ)]
    exact ((sail_flies i).silent_mast _).conj
  · rw [Vane.planeEnergy, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
    exact sail_energy h ..

lemma tail_resid (i j s t) (ok : i ≠ Pale.other (minor j) ∨ s = false) :
    Shadows (Pale.resid w κ i (minor j) s t) 0 := by
  apply KStrict.keelVanishC (b := haze)
  have g := h.pair i (minor j) s t (ok.imp_right Or.inl)
  kgrow [g, minor_price j, (mass_shadow i).keelBound]

lemma faint (i j) : Shadows (chord reach (bow i) (stern j)) 0 := by
  rcases i with i|i
  · exact (stern_flies j).silent_mast _
  · have g := tail_resid h (major i) (port j) false (starboard j) (.inr rfl)
    have n : major i ≠ minor (port j) := ne_of_apply_ne Prod.snd (by intro e; cases e)
    rw [Pale.resid, ← reach_chord, icon_across, ite_eq_right n, zero_mul, add_zero, KC.ofK_zero,
      sub_zero] at g
    exact g

def spring (κ : Side → K) : Matrix LowPair LowPair KC := Matrix.of fun i j =>
  if minor (port i) = minor (port j) then (κ (minor (port i)) : KC) else 0

lemma stern_offset (i j) :
    Shadows (chord reach (stern i) (stern j) -
      ↑(w (minor (port i))) * bell (stern i) (stern j) - spring κ i j) 0 := by
  have g := tail_resid h (minor (port i)) (port j) (starboard i) (starboard j)
    (.inl (ne_of_apply_ne Prod.snd (by intro e; cases e)))
  rw [Pale.resid, ← reach_chord, KC.ofK_add, KC.ofK_mul, mul_comm,
    apply_ite KC.ofK, KC.ofK_zero, sub_add_eq_sub_sub] at g
  rw [stern, stern, aim_icon]
  exact g

lemma slow (i j) : Shadows ((tick : KC)⁻¹ * spring κ i j) 0 := by
  rw [spring, Matrix.of_apply]
  split
  · have g := h.scale (minor (port i))
    rw [show Pale.other (minor (port i)) = major (port i) from rfl] at g
    apply KStrict.keelVanishC (b := haze)
    kgrow [g, major_unit (port i), tick_inverse]
  · rw [mul_zero]; exact .zero

open scoped Matrix

omit h in
set_option backward.isDefEq.respectTransparency.types false in
lemma spring_pull (y) (i) :
    (spring κ *ᵥ y) i = ↑(κ (minor (port i))) * (y (inl (port i)) + y (inr (port i))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_add]
  simp [spring, port, minor]

lemma psd (y) : 0 ≤ (star y ⬝ᵥ spring κ *ᵥ y).re := by
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [spring_pull, port, Sum.elim_inl, Sum.elim_inr, id_eq]
  rw [KC.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (conj (y (inl i)) * _ + conj (y (inr i)) * _).re
  rw [← add_mul, ← map_add, mul_comm, mul_assoc, KC.mul_conj, ← KC.ofK_mul, KC.ofK_re]
  exact mul_nonneg (h.pos _).le (KC.normSq_nonneg _)

def flight (w : Side → K) := Vane.flight Edge.bend wrench speed tick (w ∘ minor)

omit h in
lemma racer (i) : (flight w).speed i = ↑(w (minor (port i))) := by cases i <;> rfl

lemma shape : (flight w).Shape (Vane.energy reach.k chart) (Vane.signature chart) (spring κ) where
  a i j := by rw [energy_entry _ _ _ _ rfl]; exact bow_energy h ..
  g i j := by rw [signature_entry]; exact bow_sig ..
  faint i j := by rw [energy_entry _ _ _ _ rfl]; exact faint h ..
  pulse i j := by rw [signature_entry]; exact pulse ..
  diag i j := by
    rw [signature_entry, chart, Sum.elim_inr, Sum.elim_inr, dial]
    change Shadows (_ * (_ - Matrix.diagonal Vane.dial i j)) _
    rw [sub_self, mul_zero]; exact .zero
  offset i j := by
    rw [energy_entry _ _ _ _ rfl, signature_entry, racer]
    exact stern_offset h ..
  psd := psd h
  slow := slow h

lemma good [Horizontal] [Sway.MotionClear] [BookHorizontal] : (flight w).Good Vane.limit := by
  apply Vane.flight_good _ _ Edge.bend_good (fun i => Real.sqrt_pos.2 (buoy_pos i)) _
    tick_pos.ne' tick_inverse.keelVanish
  intro i
  rw [inv_pow, tick_sq, ← div_eq_inv_mul]
  exact (drifting h).minor_step i

end

/-! ### Control and graph correction -/

abbrev Index := Top ⊕ LowPair

lemma count : Fintype.card Index = 5*book.n := by
  simp [Index, Vane.Top, Dome.Strut, LowPair]; omega

lemma chart_cases (p : pins.V → Prop)
    (a : ∀ i, p (mast i)) (b : ∀ i s, p (aim i s)) (k) : p (chart k) := by
  rcases k with (k|k)|k
  · exact a k
  · exact b _ _
  · exact b _ _

lemma chart_thin : ∀ i, Thin (chart i) := by
  refine chart_cases _ ?_ (fun i s => (cast_aim i s).thin)
  rintro (i|i)
  · exact Zc.mast_thin i
  · exact (Bc.mast_thin i).ksmul _

lemma chart_price (i) : Price (-10) (chart i) := by
  have h : Price (-pitch) (chart i) := chart_cases (Price (-pitch)) (by
    rintro (i|i)
    · exact Zc.mast_cost i
    · rw [mast, Sum.elim_inr]; fprice [Bc.mast_cost i]) aim_cost i
  fprice [h]

lemma bell_free (h : reach.Free v) (p : Price 0 v) :
    ∀ i, Price 0 (bell (chart i) v) := by
  apply chart_cases (fun w => Price 0 (bell w v))
  · rintro (i|i)
    · exact Zc.mast_bell_cost h p i
    · rw [mast, Sum.elim_inr, Tap.kL]; fprice [Bc.mast_bell_cost h p i]
  · intro i s
    rw [aim_eq, Tap.addL, Tap.kL, Tap.kL, bell_R, bell_P, Deck.R, Deck.P, (h i).1,
      (h i).2, mul_zero, mul_zero, add_zero]
    exact Price.zero

lemma mast_free (h : reach.Free v) (hv : Thin v) (p : Price 0 v) (i) :
    Shadows (chord reach (mast i) (plume • v)) 0 := by
  obtain ⟨_, rfl, f⟩ := floating h hv p
  have g := Shadows.sum (s := Finset.univ) (fun j _ => (flies_float (f j)).silent_mast i)
  rw [Finset.sum_const_zero] at g
  rw [Finset.smul_sum, Tap.sumR]
  exact g

lemma row_free (h : reach.Free v) (hv : Thin v) (p : Price 0 v) (i) :
    Price pitch ((chart i).ip (reach.play v)) := by
  have g : Price 0 (chord reach (chart i) (plume • v)) := by
    refine chart_cases (fun w => Price 0 (chord reach w (plume • v)))
      (fun i => (mast_free h hv p i).price) (fun i s => ?_) i
    rw [reach_pass]
    exact (Pale.Theory.aim_price Price.zero i s).2 v hv h p
  rw [show (chart i).ip (reach.play v) = ↑plume * chord reach (chart i) (plume • v) by
    rw [reach_pass, KC.smul_def, KC.ofK_inv, mul_inv_cancel_left₀ plume_cost.ofK.ne_zero]; rfl]
  fprice [g]

def key : Index → KC := Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0))
  (fun _ => 0)) (fun _ => 0)

lemma key_cost : Price 0 key := by
  rintro (((i|i)|i)|i)
  · exact Price.one
  all_goals exact Price.zero

lemma cue : reach.Cue (pins.frame chart key) := by
  rw [show pins.frame chart key = Zc.yard by
    simp [Pins.frame_def, key, chart, Fintype.sum_sum_type, bow, mast, yard]]
  exact cueZc

variable {L : K} {U : Index → pins.V}

lemma control (p : Price 0 L) (gate : reach.Gate U) :
    Vane.Control L reach.k chart U pitch where
  good := reach.good p
  herm := reach.herm
  ballast := reach.ballast p key_cost cue
  narrow := chart_thin
  scale := chart_price
  gate := gate.thin
  test v hv hn hp := by
    have f := gate.free v hv
    refine ⟨gate.negative v hv hn, fun i => ?_, row_free f hn hp⟩
    rw [← bell_def]
    exact bell_free f hp i

namespace Correction

variable (gate : reach.Gate U) (d : Vane.Graph L reach.k chart U pitch)

lemma free (gate : reach.Gate U) (j) : reach.Free (d.x j) := gate.free _ (d.gate j)

def hit (i j) := Vane.zoom * d.kick i j
def remedy (i j) := Vane.zoom * d.rescue i j

lemma tickle (i j) : Shadows (remedy d i j - hit d i j) 0 := by
  rw [remedy, hit, ← mul_sub, ← neg_sub (d.kick ..)]
  apply High.shadows
  fprice [d.rescue_error i j]

include gate

lemma mast (i j) : Shadows (hit d (inl (inl i)) j) 0 := by
  have p : Price 0 (plume⁻¹ • d.x j) := by fprice [d.price j]
  have f : reach.Free (plume⁻¹ • d.x j) := by
    intro i
    rw [Pins.V.ip_ksmul, Pins.V.ip_ksmul, (free d gate j i).1, (free d gate j i).2, mul_zero]
    exact ⟨rfl, rfl⟩
  have g := mast_free f ((d.narrow j).ksmul _) p i
  rw [smul_inv_smul₀ plume_cost.ne_zero, chord_def] at g
  exact g

lemma bound (i j k s) (eq : chart i = aim k s) :
    (hit d i j).abs ^ 2 ≲ₖ[haze] Pale.mass (Pale.other k) * (remedy d j j).abs := by
  have h : (d.kick i j).abs ^ 2 ≲ₖ[haze]
      plank * Pale.mass (Pale.other k) * Pale.heat reach.k reach.b (d.x j) := by
    rw [Keel.Course.kick, eq]
    exact Pale.Theory.aim_trans k s _ (d.narrow j) (free d gate j)
  have g := (gate.heat _ (d.gate j) (d.narrow j)).2
  change _ ≲ₖ[haze] ((d.x j).ip (Vane.h reach.k (d.x j))).re at g
  rw [hit, remedy, Keel.Course.rescue, Matrix.neg_apply, TrackBand.pairing, Matrix.of_apply]
  unfold Vane.zoom
  kgrow [g, h]

lemma diagonal (i) : (remedy d i i).abs ≲ₖ[haze] 1 := by
  have e := (tickle d i i).norm.keelBound
  have g (k s) (eq : chart i = aim k s) : (remedy d i i).abs ≲ₖ[haze] 1 := by
    kgrow [bound gate d i i k s eq, e, (mass_shadow (Pale.other k)).keelBound]
  rcases i with (i|i)|i
  · kgrow [e, (mast gate d i (inl (inl i))).norm.keelBound]
  · exact g _ _ rfl
  · exact g _ _ rfl

lemma soft : Vane.Soft d tick where
  quiet i j := by
    rcases i with i|i
    · exact mast gate d i j
    · have g := bound gate d (inl (inr i)) j _ _ rfl
      rw [show Pale.other (major i) = minor i from rfl] at g
      change Shadows (hit ..) 0
      apply KStrict.keelVanishC (b := haze)
      kgrow [g, diagonal gate d j, minor_price i]
  slow i j := by
    have g := bound gate d (inr i) (inr j) _ _ rfl
    rw [show Pale.other (minor (port i)) = major (port i) from rfl] at g
    change Shadows (_ * remedy d _ _) _
    apply KStrict.keelVanishC (b := haze)
    kgrow [g, diagonal gate d (inr j), major_unit (port i), tick_loud,
      (tickle d (inr i) (inr j)).norm.keelBound]

end Correction

theorem stable [TrackTheory] [Horizontal] [Sway.MotionClear] [BookHorizontal]
    (p : Price 0 L) : (band L cursor 1 true).Stable (c 19) := by
  obtain ⟨_, gate⟩ := reach.gates (ι := Index)
    (by rw [count, Deck.count, Deck.k, ite_eq_right one_ne_zero])
  obtain ⟨_, _, h⟩ := Pale.Theory.aim_bend
  exact (control p gate).stable (good h) tick_cost.ofK (shape h) (Correction.soft gate)
    (by rw [count]; omega)

end Reach

theorem levelGap [TrackTheory] [Horizontal] [Sway.MotionClear] [BookHorizontal] :
    LevelGap where
  stable p h := by
    rcases h with rfl|h
    · exact Still.stable p
    · exact Dome.unit_band (Reach.stable p) h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Skiff.levelGap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff
