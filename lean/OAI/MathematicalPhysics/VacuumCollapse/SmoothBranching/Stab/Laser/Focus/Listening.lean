module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Relax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Listening

The asymptotic part of the frequency gap argument of [V] L5.
We listen at frequency ±K by demodulating, applying the
retarded filter of `Focus.Relax` about log K times, and
modulating again. All estimates are in a weighted spacetime
L² norm; the weight is set up for an energy estimate.

The iteration count is just enough that any fixed gain per
iterate gives a power of K. The filter width is infinitesimal
relative to K. So on an input of opposite parity the gain
can beat any power of K. At the same time, the number of
iterates fits in the budget for the commutator.

For the commutator estimates (`hear_comm` etc.), we exploit
an exact single-step identity from `Relax`, allowing induction
from large to small target bounds for filtered products.

Then:

* Suppression of opposite parity (`Repeats.suppressed`).
* Extracting primitives of modulated fields, assuming tiny
  filtered output, and of odd fields directly.
* Checking parity using angle families.
* Filtered energy estimate (`absorb` and `gain`): with a
  sufficiently fast decaying weight, even divergence errors
  from commuting fit just within the budget of the energy
  estimate. Conclusion: `Venue.dip`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open WJ Ultra
open _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory Gauge
open scoped Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : Scale} {f : Hy (X → E)}

namespace Yard

variable (Y : Yard W)

/-- Exponential decay rate of the testing weight. -/
def rate : Hy ℝ := Real.log W.K / Y.δ

/-- Frequency resolution, infinitesimal relative to K. -/
def width : Hy ℝ := W.K * √Y.δ

def depth (W : Scale) : Hy ℕ := ⌈Real.log W.K⌉₊

/-- Half-period. -/
def beat (W : Scale) : Hy ℝ := π / W.K

lemma rate_pos : Ev (0 < Y.rate) := by unfold rate; ugrow [Y.pos, W.log_pos]
lemma width_pos : Ev (0 < Y.width) := by unfold width; ugrow [Y.pos, W.K_pos]
lemma width_small : Y.width ≺ W.K := by unfold width; ugrow [Y.facts, W.K_pos]
lemma width_big : Y.width ≐[W.sub] W.K := by unfold width; ugrow [Y.facts]

lemma log_big (W : Scale) : 1 ≺ Real.log W.K := by ugrow [W.huge.log.one_strict]

lemma rate_big : 1 ≺ Y.rate := by unfold rate; ugrow [Y.facts, log_big W]

lemma beat_pos (W : Scale) : Ev (0 < beat W) := by
  unfold beat; filter_upwards [W.K_pos] with i h; positivity

lemma beat_size (W : Scale) : beat W ≐ W.K⁻¹ := by unfold beat; ugrow [Real.pi_pos]

lemma depth_size (W : Scale) : Nat.cast (depth W) ≐ Real.log W.K := by
  have l : Ev (Real.log W.K ≤ depth W ∧ (depth W : ℝ) < Real.log W.K + 1) := by
    filter_upwards [W.log_pos] with i h
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one h.le⟩
  ugrow [l, log_big W, W.log_pos]

/-- Commutator price. -/
def tollTime : Hy ℝ := Real.log W.K / Y.width

lemma toll_small : Y.tollTime ≐[W.sub] W.K⁻¹ := by
  unfold tollTime
  ugrow [Y.width_big, W.log_slim, W.slim_le]

lemma balance : W.K * Y.tollTime ≺ Y.rate := by
  unfold tollTime width rate
  ugrow [Y.facts, W.K_pos, W.log_pos]

lemma depth_amplify (W : Scale) (n : ℕ) :
    Real.exp n ^ depth W ≐ W.K ^ n := by
  have h : Ev (W.K ^ n ≤ Real.exp n ^ depth W ∧
      Real.exp n ^ depth W ≤ W.K ^ n * Real.exp n) := by
    filter_upwards [W.K_pos, W.log_pos] with i hk hl
    rw [← Real.exp_nat_mul, show W.K ^ n = Real.exp (Real.log W.K * n) by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log hk], ← Real.exp_add,
        Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity),
      by rw [← add_one_mul]; gcongr; exact (Nat.ceil_lt_add_one hl.le).le⟩
  have z : Ev (0 < W.K ^ n) := W.K_pos.mono fun k => pow_pos k _
  ugrow [h, z]

def start : Hy ℝ := -Y.δ
def stop : Hy ℝ := 2 * Y.δ
def weight : Hy (X → ℝ) := TestWeight.weight Y.δ Y.rate
def tail : Hy (X → ℝ) := fun x => TestWeight.tail Y.δ Y.rate (x 0)

lemma fades : Ev (Fades Y.weight) :=
  Y.rate_pos.mono fun h => TestWeight.fades _ h
lemma ends : Ev (Ends Y.weight Y.stop) := .of_forall (TestWeight.ends _ _)

lemma short_span : Ev (Y.stop < Y.start + 1) := by
  unfold stop start; ugrow [Y.small]

lemma ends_unit : Ev (Ends Y.weight (Y.start + 1)) := by
  filter_upwards [Y.ends, Y.short_span] with i h s using h.later s.le

lemma weight_sq (x : Hy X) :
    Ev (Y.weight x ^ 2 = TestWeight.raw Y.δ Y.rate (x 0)) :=
  .of_forall (TestWeight.sq ..)

lemma weight_le {x : Hy X} (ht : Ev (Y.start ≤ x 0)) :
    Y.weight x ≲ 1 := by
  have h : Ev (Y.weight x ^ 2 ≤ 3 * Y.δ) := by
    filter_upwards [ht, Y.weight_sq x, Y.pos, Y.rate_pos] with i ht e hp hr
    rw [e]
    refine (TestWeight.mono _ hr ht).trans ?_
    rw [TestWeight.raw, start, neg_add_cancel, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact max_le (by linarith) (by positivity)
  ugrow [h, Y.small]

lemma weight_lower {x : Hy X} (ht : Ev (x 0 ≤ Y.δ)) :
    1 ≲[W.poly] Y.weight x := by
  have h : Ev (Y.δ * (W.K ^ 2)⁻¹ ≤ Y.weight x ^ 2) := by
    filter_upwards [ht, Y.weight_sq x, Y.pos, Y.rate_pos, W.K_pos] with i ht e hp hr hk
    rw [e]
    refine le_trans ?_ (TestWeight.mono _ hr ht)
    have q : -(Y.δ + Y.δ) * Y.rate = -(2 * Real.log W.K) := by unfold rate; field_simp; ring
    rw [TestWeight.raw, q, Real.exp_neg, two_mul (Real.log _), Real.exp_add, Real.exp_log hk,
      sq, two_mul Y.δ, add_sub_cancel_right, max_eq_left hp.le]
  ugrow [h, Y.facts, W.K_pos, W.sub_le, W.K_poly]

lemma tail_cd : Ev (ContDiff ℝ 1 Y.tail) :=
  .of_forall ((TestWeight.tail_cd ..).comp (contDiff_apply ..))

lemma tail_pd (x : Hy X) (i : Hy (Fin 4)) :
    Ev (pd i Y.tail x = if i = 0 then -(Y.weight x ^ 2) else 0) := by
  filter_upwards [Y.weight_sq x] with j e
  let p : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h := DFunLike.congr_fun
    ((TestWeight.tail_deriv Y.δ Y.rate _).comp_hasFDerivAt x p.hasFDerivAt).fderiv
    (Pi.single i 1)
  rw [e]
  exact h.trans (by simp [p, Pi.single_apply, eq_comm]; split <;> simp)

lemma tail_size (x : Hy X) : Y.rate * Y.tail x ≲ Y.weight x ^ 2 := by
  have h : Ev (0 ≤ Y.tail x ∧ Y.rate * Y.tail x ≤ Y.weight x ^ 2) := by
    filter_upwards [Y.rate_pos, Y.weight_sq x] with i p e
    rw [e]
    exact TestWeight.tail_le _ p _
  ugrow [h, Y.rate_pos]

abbrev Window (x : Hy X) : Prop := Ev (Y.start ≤ x 0 ∧ x 0 < Y.stop)

abbrev Live (f : Hy (X → E)) := Ev (Sound Y.start f)

def yn : Hy ((X → E) → ℝ) := wn Y.weight

lemma yn_nn (f : Hy (X → E)) : Ev (0 ≤ Y.yn f) := .of_forall (wn_nonneg ..)

variable {Y} {A : Hy ℝ}

lemma Live.loc (h : Y.Live f) : Loc Global ∞ f :=
  ⟨h.mono fun s => s.cd, h.mono fun s => s.cp, fun _ => trivial⟩

lemma live (cen : Y.Center) (hf : Y.Forward f) : Y.Live f := by
  filter_upwards [hf.sm, hf.cp, hf.starts cen] with i s k h
  exact ⟨s, k, fun x hx => by
    by_contra hy; exact lt_asymm (h x (subset_tsupport _ hy)) hx⟩

lemma Live.major (h : Y.Live f) :
    Major volume (fun x M => Y.weight x * ‖f x‖ ≲ M * Y.yn f) :=
  h.loc.w_major (Y.fades.mono fun f => f.cont)

lemma Live.off (h : Y.Live f) {x : Hy X} (hx : ¬Y.Window x) :
    Ev (Y.weight x = 0 ∨ f x = 0) := by
  unfold Window at hx
  filter_upwards [h, Y.ends, ev_not.mpr hx] with i s e n
  rcases lt_or_ge (x 0) Y.start with l|l
  · exact .inr (s.start x l)
  · exact .inl (e x (not_lt.mp (fun h => n ⟨l, h⟩)))

lemma Live.bound {b : Budget} (h : Y.Live f)
    (k : Major volume (fun x M => Y.Window x → Y.weight x * ‖f x‖ ≲[b] M * A)) :
    Y.yn f ≲[b] A := by
  apply wn_of
  majorize [k] with x M t
  by_cases hx : Y.Window x
  · exact t hx
  · have z : Ev (Y.weight x * ‖f x‖ = 0) := (h.off hx).mono fun t => by rcases t with t|t <;> simp [t]
    ugrow [z]

/-- Coefficients slow on the testing window. We ask for full conormal
regularity here, though for the commutator only time regularity matters. -/
structure Patient (Y : Yard W) (f : Hy (X → E)) : Prop where
  cd : Ev (ContDiff ℝ ∞ f)
  mag {x : Hy X} : Y.Window x → Magnify Budget.base 1 (rr W.K x) x 1 f

lemma Patient.dt (h : Y.Patient f) : Y.Patient (pd 0 f) where
  cd := h.cd.mono fun s => s.pd _ (by decide)
  mag {x} hx := by
    simpa only [div_one] using (h.mag hx).dt (.of_forall one_ne_zero) (rr_ne W x)

variable {L : Hy (X → E →L[ℝ] F)}

protected lemma Live.act (hf : Y.Live f) (h : Y.Patient L) : Y.Live (act L f) := by
  filter_upwards [hf, h.cd] with i s c using s.act c

lemma Patient.op (h : Y.Patient L) (hf : Y.Live f) :
    Y.yn (act L f) ≲ Y.yn f := by
  apply Budget.bound_base.mp
  apply (hf.act h).bound
  majorize [hf.major] with x M m hx
  unfold act
  vgrow [(h.mag hx).value, m]

/-! ### Commutator estimates -/

variable {n : Hy ℕ}

lemma Live.low_live (hf : Y.Live f) (n : Hy ℕ) :
    Y.Live (low Y.width n f) := by
  filter_upwards [hf, Y.width_pos] with i s p using s.low p _

lemma Live.low_error (hf : Y.Live f) (n : Hy ℕ) (h : Y.Patient L) :
    Y.Live (lowError Y.width n L f) := by
  filter_upwards [hf, h.cd, Y.width_pos] with i s c p using s.lowError p c _

namespace Patient

variable [CompleteSpace E] [CompleteSpace F]

private lemma step (h : Y.Patient L) (hf : Y.Live f) (hn : Nat.cast n ≲ Real.log W.K) :
    ∃ (k : Hy ℕ) (g : Hy (X → E)), (Nat.cast k ≲ Real.log W.K) ∧ Y.Live g ∧
      (Y.yn g ≲ Y.yn f) ∧ Ev (low Y.width k g = low Y.width n f) ∧
      Y.yn (boost Y.width (lowError Y.width n L f)) ≲
        Y.tollTime * Y.yn (low Y.width k (act (pd 0 L) g)) := by
  have step : Ev (∃ k ≤ n, ∃ g : X → E, Sound Y.start g ∧ Y.yn g ≤ Y.yn f ∧
      low Y.width k g = low Y.width n f ∧
      Y.yn (boost Y.width (lowError Y.width n L f)) ≤
        (n:ℝ) * (Y.width⁻¹ * Y.yn (low Y.width k (act (pd 0 L) g)))) := by
    filter_upwards [hf, h.cd, Y.width_pos, Y.fades, Y.ends_unit] with i s c p w e
    exact comm_est p c w e s _
  simp only [ev_exists, ev_and] at step
  obtain ⟨k, l, g, s, m, e, b⟩ := step
  refine ⟨k, g, ?_, s, ?_, e, ?_⟩
  · have le : Ev (0 ≤ (k:ℝ) ∧ (k:ℝ) ≤ n) :=
      l.mono fun l => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr l⟩
    ugrow [le, hn]
  · ugrow [m, Y.yn_nn g]
  · unfold tollTime
    ugrow [b, hn, Y.yn_nn (boost Y.width (lowError Y.width n L f))]

omit [CompleteSpace E] in
private lemma close_step (h : Y.Patient L) (hf : Y.Live f) (n : Hy ℕ)
    (left : Y.yn (low Y.width n f) ≲ A)
    (err : Y.yn (boost Y.width (lowError Y.width n L f)) ≲ A) :
    Y.yn (low Y.width n (act L f)) ≲ A := by
  have le : Ev (Y.yn (low Y.width n (act L f)) ≤
      Y.yn (boost Y.width (lowError Y.width n L f)) + Y.yn (act L (low Y.width n f))) := by
    filter_upwards [hf.low_error n h, (hf.low_live n).act h, Y.fades, Y.ends_unit,
      Y.width_pos] with i t s w e p
    have k := (w.add t s).trans (add_le_add (w.unboost_le e p t) le_rfl)
    rwa [lowError, sub_add_cancel] at k
  ugrow [le, h.op (hf.low_live n), left, err, Y.yn_nn (low Y.width n (act L f))]

/-- Bootstrap. Each commutator step makes the range of bounds wider by an
additional factor, the reciprocal of the filter price. -/
private lemma boot (j : ℕ) (h : Y.Patient L) (hf : Y.Live f)
    (hn : Nat.cast n ≲ Real.log W.K)
    (left : Y.yn (low Y.width n f) ≲ A)
    (raw : Y.tollTime ^ j * Y.yn f ≲ A) :
    Y.yn (low Y.width n (act L f)) ≲ A := by
  induction j generalizing L f n A with
  | zero =>
    have le : Ev (Y.yn (low Y.width n (act L f)) ≤ Y.yn (act L f)) := by
      filter_upwards [hf.act h, Y.fades, Y.width_pos] with i s w p using w.low_le p s _
    ugrow [le, h.op hf, raw, Y.yn_nn (low Y.width n (act L f))]
  | succ j ih =>
    obtain ⟨k, g, l, s, m, e, b⟩ := h.step hf hn
    have eq : Ev (Y.yn (low Y.width k g) = Y.yn (low Y.width n f)) :=
      e.mono fun h => congrArg Y.yn h
    simp only [pow_succ] at raw
    have sharper : Y.yn (low Y.width k (act (pd 0 L) g)) ≲ A / Y.tollTime :=
      ih h.dt s l (by ugrow [eq, left, Y.toll_small, W.K_sub]) (by ugrow [raw, m, Y.toll_small, W.K_sub])
    exact h.close_step hf n left (by ugrow [sharper, b])

end Patient

lemma pay_poly {s B : Hy ℝ} (p : ℕ) (hs : Ev (|s ^ p| * W.K ≤ 1))
    (h : B ≲[W.poly] A) :
    ∃ j : ℕ, s^j * B ≲ A := by
  obtain ⟨k, e⟩ := W.poly_iff.mp h
  have u : Ev (|s^(p*k)*B| ≤ |A|) := by
    filter_upwards [e, hs, W.K_pos] with i l t pos
    rw [abs_mul, pow_mul, abs_pow]
    refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) t)
  exact ⟨p*k, by ugrow [u]⟩

namespace Patient

variable [CompleteSpace E] [CompleteSpace F]

lemma through (h : Y.Patient L) (hf : Y.Live f) (hn : Nat.cast n ≲ Real.log W.K)
    (left : Y.yn (low Y.width n f) ≲ A)
    (raw : Y.yn f ≲[W.poly] A) :
    Y.yn (low Y.width n (act L f)) ≲ A := by
  obtain ⟨j, e⟩ := pay_poly (s := Y.tollTime) 2 (by ugrow [Y.toll_small, W.K_sub]) raw
  exact h.boot j hf hn left e

lemma low_comm (h : Y.Patient L) (hf : Y.Live f) (hn : Nat.cast n ≲ Real.log W.K)
    (left : Y.yn (low Y.width n f) ≲ A)
    (raw : Y.yn f ≲[W.poly] A) :
    (Y.yn (lowError Y.width n L f) ≲ Y.tollTime * A) ∧
    (Y.yn (pd 0 (lowError Y.width n L f)) ≲ W.K * Y.tollTime * A) := by
  obtain ⟨k, g, l, s, m, e, b⟩ := h.step hf hn
  have eq : Ev (Y.yn (low Y.width k g) = Y.yn (low Y.width n f)) :=
    e.mono fun h => congrArg Y.yn h
  have sharper : Y.yn (low Y.width k (act (pd 0 L) g)) ≲ A :=
    h.dt.through s l (by ugrow [eq, left]) (by ugrow [m, raw])
  let t : Hy (X → F) := lowError Y.width n L f
  have big : Y.yn (boost Y.width t) ≲ Y.tollTime * A := by ugrow [sharper, b]
  have u : Ev (Y.yn t ≤ Y.yn (boost Y.width t) ∧ Y.yn (pd 0 t) ≤
      Y.width * (2 * Y.yn (boost Y.width t))) := by
    filter_upwards [hf.low_error n h, Y.fades, Y.ends_unit, Y.width_pos] with i t w e p
    exact ⟨w.unboost_le e p t, w.pd_le e p t⟩
  constructor
  · ugrow [u, big, Y.yn_nn t]
  · ugrow [u, big, Y.yn_nn (pd 0 t), Y.width_small]

end Patient

def pass (Y : Yard W) : Hy (ℝ → (X → E) → X → E) :=
  fun r f => low Y.width (depth W) (chime W.K r f)

def hear (Y : Yard W) : Hy (ℝ → (X → E) → X → E) :=
  listen W.K Y.width (depth W)

def clash (Y : Yard W) : Hy (ℝ → (X → E →L[ℝ] F) → (X → E) → X → F) :=
  listenError W.K Y.width (depth W)

abbrev Phase (r : ℝ) := r = 0 ∨ r = π/2

structure Hears (Y : Yard W) (f : Hy (X → E)) (A : Hy ℝ) : Prop where
  live : Y.Live f
  raw : Y.yn f ≲[W.poly] A
  left : Y.yn (Y.hear 0 f) ≲ A
  right : Y.yn (Y.hear (π/2) f) ≲ A

protected lemma Live.chime (hf : Y.Live f) (r : Hy ℝ) : Y.Live (chime W.K r f) :=
  hf.mono fun h => h.chime ..

lemma Live.chime_le (hf : Y.Live f) (r : Hy ℝ) :
    Y.yn (chime W.K r f) ≲ Y.yn f := by
  have le : Ev (Y.yn (chime W.K r f) ≤ Y.yn f) := by
    filter_upwards [hf, Y.fades] with i s w using w.chime_le s ..
  ugrow [le, Y.yn_nn (chime W.K r f)]

lemma Live.hear_live (hf : Y.Live f) (r : Hy ℝ) : Y.Live (Y.hear r f) := by
  filter_upwards [hf, Y.width_pos] with i s p using s.listen p ..

lemma Live.clash_live (hf : Y.Live f) (r : Hy ℝ) (h : Y.Patient L) :
    Y.Live (Y.clash r L f) := by
  filter_upwards [hf, h.cd, Y.width_pos] with i s c p using s.listenError p c ..

lemma Live.both (hf : Y.Live f) {r : ℝ} (hr : Phase r) :
    Y.yn (Y.pass r f) ≲ Y.yn (Y.hear 0 f) + Y.yn (Y.hear (π/2) f) := by
  have le : Ev (Y.yn (Y.pass r f) ≤ Y.yn (Y.hear 0 f) + Y.yn (Y.hear (π/2) f)) := by
    filter_upwards [hf, Y.fades, Y.width_pos] with i s w p
    exact w.listen_both s p _ _ _ hr
  ugrow [le, Y.yn_nn (Y.pass r f)]

lemma Hears.bound (hf : Y.Hears f A) {r : ℝ} (hr : Phase r) :
    Y.yn (Y.hear r f) ≲ A := by
  rcases hr with rfl|rfl
  · exact hf.left
  · exact hf.right

lemma Hears.filtered (hf : Y.Hears f A) {r : ℝ} (hr : Phase r) :
    Y.yn (Y.pass r f) ≲ A := by ugrow [hf.live.both hr, hf.left, hf.right]

lemma hear_comm [CompleteSpace E] [CompleteSpace F]
    (h : Y.Patient L) (hf : Y.Hears f A) (s : Hy ℝ) :
    (Y.yn (Y.clash s L f) ≲ Y.tollTime * A) ∧
    Y.yn (pd 0 (Y.clash s L f)) ≲ W.K * Y.tollTime * A := by
  let c : Hy (ℝ → X → F) := fun r => lowError Y.width (depth W) L (chime W.K r f)
  have cost (r : ℝ) (hr : Phase r) :
      (Y.yn (c r) ≲ Y.tollTime * A) ∧ (Y.yn (pd 0 (c r)) ≲ W.K * Y.tollTime * A) :=
    h.low_comm (hf.live.chime r) (by ugrow [depth_size W]) (hf.filtered hr)
      (by ugrow [hf.raw, hf.live.chime_le r])
  have snd (r : ℝ) : Y.Live (c r) := (hf.live.chime r).low_error _ h
  have le : Ev (Y.yn (Y.clash s L f) ≤ Y.yn (c 0) + Y.yn (c (π/2)) ∧
      Y.yn (pd 0 (Y.clash s L f)) ≤ Y.yn (pd 0 (c 0)) + Y.yn (pd 0 (c (π/2))) +
        |W.K| * (Y.yn (c 0) + Y.yn (c (π/2)))) := by
    filter_upwards [snd 0, snd (π/2), Y.fades] with i a b w
    rw [clash, listenError_eq]
    exact ⟨w.mixer_le a b .., w.mixer_pd_le a b ..⟩
  constructor <;> ugrow [le, cost 0 (.inl rfl), cost (π/2) (.inr rfl),
    Y.yn_nn (Y.clash s L f), Y.yn_nn (pd 0 (Y.clash s L f))]

/-! ### Parity -/

/-- Odd parity, expressed as suppressibility by standard-order finite
differences to any polynomial precision. The pointwise requirement
simplifies the interface here. -/
def Alternates (Y : Yard W) (f : Hy (X → E)) :=
  ∀ A : Hy ℝ, (1 ≲[W.poly] A) → ∃ n : ℕ, ∀ x : Hy X, Y.Here x →
    ‖(tap (beat W))^[n] f x‖ ≲ A

/-- Even parity. -/
def Repeats (Y : Yard W) (f : Hy (X → E)) :=
  ∀ r : ℝ, Phase r → Y.Alternates (chime W.K r f)

/-- A location condition sufficient for using the parity. -/
def Inside (Y : Yard W) (f : Hy (X → E)) :=
  ∀ x : Hy X, ¬ Y.Here x → Ev (f x = 0)

lemma inside (hf : Y.Local f) : Y.Inside f := fun _ hx => hf.off hx

lemma Inside.chiming (hf : Y.Inside f) (r : Hy ℝ) : Y.Inside (chime W.K r f) :=
  fun x hx => (hf x hx).mono fun e => by dsimp only at *; rw [chime_eq, e, smul_zero]

lemma beat_small (Y : Yard W) : beat W ≺ Y.δ := by
  ugrow [beat_size W, W.K_sub, Y.facts]

lemma Here.back_iff {s : Hy ℝ} (hs : s ≲ Y.δ) (x : Hy X) :
    Y.Here (back s x) ↔ Y.Here x := by
  unfold Here back
  constructor
  · intro h
    have e : Ev (x = (x - s • tx 1 0) + s • tx 1 0) := .of_forall (sub_add_cancel ..).symm
    vgrow [e, h, hs]
  · intro h; vgrow [h, hs]

lemma Inside.tapping (hf : Y.Inside f) : Y.Inside (tap (beat W) f) := by
  intro x hx
  have hy : ¬ Y.Here (back (beat W) x) :=
    mt (Here.back_iff (by ugrow [Y.beat_small]) x).mp hx
  filter_upwards [hf x hx, hf _ hy] with i e g
  simp [tap, lag, e, g]

lemma Inside.iter (hf : Y.Inside f) (j : ℕ) : Y.Inside ((tap (beat W))^[j] f) := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih => exact ih hf.tapping

lemma Alternates.cheap (par : Y.Alternates f) (hf : Y.Live f)
    (loc : Y.Inside f) (tar : 1 ≲[W.poly] A) :
    ∃ j : ℕ, Y.yn ((tap (beat W))^[j] f) ≲ A := by
  obtain ⟨j, h⟩ := par A tar
  have s : Y.Live ((tap (beat W))^[j] f) := by
    filter_upwards [hf, beat_pos W] with i t p using t.tap_iter p.le j
  refine ⟨j, Budget.bound_base.mp (s.bound ?_)⟩
  majorize [Y.unit] with x M m hx
  by_cases l : Y.Here x
  · ugrow [m l, h x l, Y.weight_le ((ev_and.mp hx).1)]
  · vgrow [loc.iter j x l]

lemma negligible {B : Hy ℝ} (h : B ≲[W.poly] 1)
    (hit : ∀ n : ℕ, W.K ^ n * A ≲ B) :
    A ≺[W.poly] 1 := by
  intro bad
  have both : B ≲[W.poly] A := by ugrow [bad, h]
  obtain ⟨n, e⟩ := W.poly_iff.mp both
  have step := hit (n+1)
  simp only [pow_succ] at step
  have p : Ev (0 < W.K ^ n) := W.K_pos.mono fun k => pow_pos k _
  exact (show W.K ≺ W.K by ugrow [step, e, bad, p, W.K_sub]) (by ugrow [])

lemma Alternates.suppressed [CompleteSpace E] (par : Y.Alternates f) (hf : Y.Live f)
    (loc : Y.Inside f) (poly : Y.yn f ≲[W.poly] 1) :
    Y.yn (low Y.width (depth W) f) ≺[W.poly] 1 := by
  apply negligible (B := |Y.yn f| + 1) (by ugrow [poly])
  intro n
  obtain ⟨j, e⟩ := par.cheap hf loc (A := (W.K ^ n)⁻¹) (by ugrow [W.Kpow_poly n])
  have tiny : Ev (Real.exp n * beat W * Y.width ≤ 2⁻¹) := by
    ugrow [beat_size W, Y.width_small]
  have le : Ev (Real.exp n ^ depth W * Y.yn (low Y.width (depth W) f) ≤
      2^j * (Y.yn f + Real.exp n ^ depth W * Y.yn ((tap (beat W))^[j] f))) := by
    filter_upwards [hf, Y.fades, Y.ends_unit, Y.width_pos, beat_pos W, tiny] with i s w g p b t
    exact w.suppress b.le g p (Real.one_le_exp (Nat.cast_nonneg n)) t s j _
  have p : Ev (0 < Real.exp n ^ depth W) := .of_forall (pow_pos (Real.exp_pos _) _)
  ugrow [p, le, e, depth_amplify W n, Y.yn_nn (low Y.width (depth W) f)]

lemma Repeats.suppressed [CompleteSpace E] (par : Y.Repeats f) (hf : Y.Live f)
    (loc : Y.Inside f) (poly : Y.yn f ≲[W.poly] 1) (r : Hy ℝ) :
    Y.yn (Y.hear r f) ≺[W.poly] 1 := by
  have k (s : ℝ) (hs : Phase s) : Y.yn (Y.pass s f) ≺[W.poly] 1 :=
    (par s hs).suppressed (hf.chime s) (loc.chiming s) (by ugrow [hf.chime_le s, poly])
  have le : Ev (Y.yn (Y.hear r f) ≤ Y.yn (Y.pass 0 f) + Y.yn (Y.pass (π/2) f)) := by
    filter_upwards [hf, Y.fades, Y.width_pos] with i s w p using w.listen_le s p ..
  ugrow [le, k 0 (.inl rfl), k (π/2) (.inr rfl), Y.yn_nn (Y.hear r f)]

/-! ### Extracting primitives -/

lemma sp_back (s : ℝ) (x : X) : sp (back s x) = sp x := by
  ext i
  simp [back, sp]

lemma rr_back (K s : ℝ) (x : X) : rr K (back s x) = rr K x := by
  simp [rr, radius, sp_back]

lemma dw_fades (W : Scale) : Ev (Fades (dw W)) := by
  filter_upwards [dw_cont W] with i h
  exact ⟨h, fun x s _ => by simp [dw, rr_back]⟩

lemma xw_fades (W : Scale) : Ev (Fades (xw W)) := by
  filter_upwards [xw_cont W] with i h
  exact ⟨h, fun x s _ => by simp [xw, rr_back]⟩

lemma Alternates.primitive [CompleteSpace E] (par : Y.Alternates f) (hf : Y.Live f)
    (loc : Y.Inside f) (tar : 1 ≲[W.poly] A) :
    ∃ g : Hy (X → E), Loc Global ∞ g ∧ (dn W g ≲ dn W f / W.K) ∧
      RingMajor W fun x M => rr W.K x ^ 3 * ‖f x - pd 0 g x‖ ≲ M * A := by
  obtain ⟨n, b⟩ := par A tar
  have ex : Ev (∃ g, Sound Y.start g ∧ dn W g ≤ n * (beat W * dn W f) ∧
      pd 0 g = f - (tap (beat W))^[n] f) := by
    filter_upwards [hf, beat_pos W, dw_fades W] with i s p w
    exact w.tap_primitive p.le s n
  simp only [ev_exists, ev_and] at ex
  obtain ⟨g, s, l, e⟩ := ex
  have nn : Ev (0 ≤ dn W g) := .of_forall (wn_nonneg ..)
  refine ⟨g, Live.loc s, by ugrow [nn, l, beat_size W], ?_⟩
  ring_maj [Y.floor] with x M m
  have z : Ev (f x - pd 0 g x = (tap (beat W))^[n] f x) := by
    filter_upwards [e] with i e
    rw [e, Pi.sub_apply, sub_sub_cancel]
  by_cases hx : Y.Here x
  · vgrow [z, b x hx, m hx, hx.rr_le, Y.small, rr_size W x]
  · vgrow [z, loc.iter n x hx]

/-- Conclusion of the frequency gap estimate. -/
def Dip (Y : Yard W) (f : Hy (X → E)) :=
  ∀ r : ℝ, Phase r →
    ∃ g : Hy (X → E), Loc Global ∞ g ∧ (xn W g ≲[W.sub] xn W f / W.K) ∧
      RingMajor W fun x M => Y.Wide x → ‖chime W.K r f x - pd 0 g x‖ ≺₀[W.poly] M

lemma Live.dip [CompleteSpace E] (hf : Y.Live f)
    (h : ∀ r : ℝ, Phase r → Y.yn (Y.hear r f) ≺[W.poly] 1) : Y.Dip f := by
  intro r hr
  have tiny : Y.yn (Y.pass r f) ≺[W.poly] 1 := by
    ugrow [hf.both hr, h 0 (.inl rfl), h (π/2) (.inr rfl)]
  have s : Y.Live (Y.pass r f) := (hf.chime r).low_live _
  have ex : Ev (∃ g, Sound Y.start g ∧
      xn W g ≤ depth W * (Y.width⁻¹ * xn W (chime W.K r f)) ∧
      Past (Y.start+1) (pd 0 g) (chime W.K r f - Y.pass r f)) := by
    filter_upwards [hf.chime r, xw_fades W, Y.width_pos] with i s w p
    exact w.low_primitive p s _
  simp only [ev_exists, ev_and] at ex
  obtain ⟨g, u, m, t⟩ := ex
  refine ⟨g, Live.loc u, ?_, ?_⟩
  · have le : Ev (0 ≤ xn W g ∧ 0 ≤ xn W (chime W.K r f) ∧ xn W (chime W.K r f) ≤ xn W f) := by
      filter_upwards [hf, xw_fades W] with i s w
      exact ⟨wn_nonneg .., wn_nonneg .., w.chime_le s ..⟩
    ugrow [le, m, Y.width_big, depth_size W, W.log_slim, W.slim_le]
  majorize [s.major] with x M k hx
  have lt : Ev (x 0 ≤ Y.δ) := by
    filter_upwards [hx] with i l
    exact (le_abs_self _).trans ((norm_le_pi_norm x _).trans l.le)
  have e : Ev (chime W.K r f x - pd 0 g x = Y.pass r f x) := by
    filter_upwards [t, lt, Y.pos, Y.short_span] with i u l p q
    rw [u x (lt_trans (by unfold stop; linarith) q), Pi.sub_apply, sub_sub_cancel]
  vgrow [k, tiny, e, Y.weight_lower lt, hx.here.rr_poly, rr_size W x]

end Yard

/-! ### Checking parity by angle families -/

variable {b : Budget} {A B : Hy ℝ}

lemma sj_difference {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p q : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (hp : SmoothJetAt b 1 p x) (hq : SmoothJetAt b 1 q x)
    (hpq : SmoothJetAt b A (fun y => p y - q y) x)
    (hg : ∀ z : Hy F, Ev (z ∈ segment ℝ (p x) (q x)) → SmoothJetAt b B g z) :
    SmoothJetAt b (B*A) (fun y => g (p y) - g (q y)) x :=
  ⟨hpq.jet.comp_sub hp.jet hq.jet (fun z h => (hg z h).jet),
    ((hp.comp_left (hg _ (.of_forall (left_mem_segment ..)))).sub
      (hq.comp_left (hg _ (.of_forall (right_mem_segment ..))))).sm_if⟩

lemma zoom_recenter (s r : ℝ) (x z v : X) :
    zoom s r (zoom s r x z) (v-z) = zoom s r x v := by
  ext; simp only [zoom_apply, Pi.sub_apply]; ring

lemma Magnify.recenter {s r : Hy ℝ} {x z : Hy X}
    (h : Magnify b s r (zoom s r x z) A f)
    (hz : ‖z‖ ≲[b] 1) :
    SmoothJetAt b A (fun v => f (zoom s r x v)) z := by
  have j : SmoothJetAt b 1 (fun v => v - z) z :=
    (JAt.id hz).sub (.const hz)
  simpa only [zoom_recenter] using j.comp_left (h.congr_point (.of_forall (sub_self _).symm))

lemma h_size (W : Scale) :
    Ev (0 < h W) ∧ (h W ≐ W.a ^ 3 * √W.a) ∧
    (h W ≺[W.sub] 1) ∧ (W.K⁻¹ ≺[W.sub] h W) ∧ h W ≐[W.poly] 1 := by
  unfold h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ugrow [W.a_pos, W.a_poly, W.a_sub, W.a_pow]

lemma back_zoom {s : ℝ} (hs : s ≠ 0) (r t : ℝ) (x v : X) :
    back t (zoom s r x v) = zoom s r x (v - (t/s) • tx 1 0) := by
  ext i; unfold back
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.sub_apply, zero_zoom, Pi.smul_apply, tx_zero, smul_eq_mul, mul_one,
      mul_sub, mul_div_cancel₀ _ hs, add_sub_assoc]
  | succ i => simp [zoom_apply]

def Film (W : Scale) (x : Hy X) (g : Hy (ℝ → X → E)) (A : Hy ℝ) :=
  ∀ u : Hy ℝ, Magnify W.sub (h W) 0 x A (g u)

namespace Yard

variable {Y : Yard W} {g : Hy (ℝ → X → E)} {x : Hy X}

lemma Here.zoom_here (hx : Y.Here x) {s r : Hy ℝ}
    (hs : s ≲ Y.δ) (hr : r ≲ Y.δ) {z : Hy X} (hz : ‖z‖ ≲ 1) :
    Y.Here (zoom s r x z) := by
  apply here
  · simp only [zero_zoom]; vgrow [hx.t, hs, hz]
  · simp only [sp_zoom]; vgrow [hx.sp, hr, size_x z, hz]

lemma beat_step [CompleteSpace E]
    (hf : ∀ x : Hy X, Y.Here x → Magnify W.sub (h W) 0 x A f)
    (hx : Y.Here x) :
    Magnify W.sub (h W) 0 x (A * √W.a) (fun y => f y - lag (beat W) f y) := by
  let d : Hy X := (beat W / h W) • tx 1 0
  have size : ‖d‖ ≲ √W.a := by
    unfold d; vgrow [h_size W, W.a_pos, W.a_pow, beat_size W]
  have j : SmoothJetAt W.sub 1 (fun v : X => v) 0 := .id (by simp only [norm_zero]; ugrow [])
  have k : SmoothJetAt W.sub 1 (fun v => v - d) 0 := j.sub (.const (by ugrow [size, W.a_sub]))
  refine (sj_difference (A := √W.a) (g := fun v => f (zoom (h W) 0 x v))
    j k ?_ ?_).congr ?_
  · simp only [sub_sub_cancel]; exact .const (by ugrow [size])
  · intro z hz
    have l : Ev (‖z‖ ≤ ‖d‖) := by
      filter_upwards [hz] with i p
      simpa [Metric.mem_closedBall] using segment_subset_closedBall_left _ _ p
    have b : ‖z‖ ≲ 1 := by ugrow [l, size, W.a_sub]
    exact (hf _ (hx.zoom_here (by ugrow [h_size W, Y.facts])
      (by ugrow [h_size W, Y.facts]) b)).recenter (by ugrow [b])
  · filter_upwards [(h_size W).1] with i s
    exact .of_forall fun v => by dsimp only; rw [lag, back_zoom s.ne']

private lemma film_bound [CompleteSpace E]
    (mag : ∀ x : Hy X, Y.Here x → Film W x g A)
    (shift : ∀ x : Hy X, Y.Here x → ∀ u : Hy ℝ, Ev (g (u+π) x = -g u x))
    (trace : ∀ x : Hy X, Y.Here x → Ev (f x = g (W.K*x 0) x))
    (j : ℕ) (hx : Y.Here x) :
    ‖(tap (beat W))^[j] f x‖ ≲[W.sub] A * (√W.a)^j := by
  induction j generalizing f g A with
  | zero =>
    simp only [Function.iterate_zero_apply]
    vgrow [(mag x hx (W.K*x 0)).value, trace x hx]
  | succ j ih =>
    let p : Hy (ℝ → X → E) :=
      fun u y => (2:ℝ)⁻¹ • (g u y - lag (beat W) (g u) y)
    simp only [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    have hy {z : Hy X} (hz : Y.Here z) : Y.Here (back (beat W) z) :=
      (Here.back_iff (by ugrow [Y.beat_small]) z).mpr hz
    apply ih (g := p)
    · intro z hz u
      unfold p
      jgrow [beat_step (fun x h => mag x h u) hz]
    · intro z hz u
      filter_upwards [shift z hz u, shift _ (hy hz) u] with i s t
      dsimp only [p, lag]
      rw [s, t, neg_sub_neg, ← neg_sub, smul_neg]
    · intro z hz
      filter_upwards [trace z hz, trace _ (hy hz), W.K_pos,
        shift _ (hy hz) (W.K * back (beat W) z 0)] with i s t k q
      rw [show W.K * back (beat W) z 0 + π = W.K * z 0 by
        rw [back_t, beat, mul_sub, mul_div_cancel₀ _ k.ne', sub_add_cancel]] at q
      dsimp only [p, tap, lag, Pi.smul_apply, Pi.add_apply]
      rw [s, t, q, sub_neg_eq_add]

lemma alternates [CompleteSpace E] (poly : A ≲[W.poly] 1)
    (mag : ∀ x : Hy X, Y.Here x → Film W x g A)
    (shift : ∀ x : Hy X, Y.Here x → ∀ u : Hy ℝ, Ev (g (u+π) x = -g u x))
    (trace : ∀ x : Hy X, Y.Here x → Ev (f x = g (W.K*x 0) x)) :
    Y.Alternates f := by
  intro B tar
  have l : A ≲[W.poly] B := by ugrow [poly, tar]
  obtain ⟨j, s⟩ := pay_poly (s := √W.a) 9 (by ugrow [W.props]) l
  refine ⟨j+1, fun x hx => ?_⟩
  have m := film_bound mag shift trace (j+1) hx
  simp only [pow_succ] at m
  ugrow [m, s, W.a_sub, W.a_pos]

lemma repeats [CompleteSpace E] (poly : A ≲[W.poly] 1)
    (mag : ∀ x : Hy X, Y.Here x → Film W x g A)
    (shift : ∀ x : Hy X, Y.Here x → ∀ u : Hy ℝ, Ev (g (u+π) x = g u x))
    (trace : ∀ x : Hy X, Y.Here x → Ev (f x = g (W.K*x 0) x)) :
    Y.Repeats f := by
  intro r _
  apply alternates (g := fun u x => Real.cos (r-u) • g u x) poly
  · intro x hx u
    have c : Ev (|Real.cos (r-u)| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
    jgrow [mag x hx u, c]
  · intro x hx u
    filter_upwards [shift x hx u] with i s
    rw [s, ← sub_sub, Real.cos_sub_pi, neg_smul]
  · intro x hx
    filter_upwards [trace x hx] with i s
    rw [chime_eq, s]

end Yard

/-! ### Gap estimate: ordinary identities -/

section
variable {f : X → E} {p : X → Current E} {a D : ℝ}

protected lemma Sound.grad (hf : Sound a f) : Sound a (grad f) := by
  refine ⟨contDiff_pi.mpr (fun i => (hf.pd i).cd), .of_support_subset_isCompact hf.cp ?_,
    fun x hx => funext fun i => (hf.pd i).start x hx⟩
  intro x hx
  by_contra hn; apply hx
  exact funext fun _ => (notMem_tsupport_iff_eventuallyEq.mp hn).pd_eq.trans pd_zero

protected lemma Sound.flux (hp : Sound a p) : Sound a (flux p) :=
  hp.grad.map divFlux

lemma grad_pd (hf : Sound a f) (i : Fin 4) :
    grad (pd i f) = pd i (grad f) := by
  funext x j
  rw [← pd_apply hf.grad.diff]
  exact pd_comm (hf.cd.contDiffAt.of_le (by decide)) ..

def upstream : E →L[ℝ] Current E :=
  ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) 0

lemma upstream_apply (e : E) (i : Fin 4) :
    upstream e i = if i = 0 then e else 0 :=
  Pi.single_apply (0 : Fin 4) e i

lemma flux_upstream {x : X} (hf : DifferentiableAt ℝ f x) :
    flux (fun y => upstream (f y)) x = pd 0 f x := by
  simp [flux_eq, pd_clm_comp _ hf, upstream_apply]

lemma flux_scale (p : X → Current E) (x : X) (c : ℝ) :
    flux (c • p) x = c • flux p x := by
  simp [flux_eq, pd_const_smul, Finset.smul_sum]

lemma flux_smul {x : X} {c : X → ℝ} (hc : DifferentiableAt ℝ c x)
    (hp : DifferentiableAt ℝ p x) :
    flux (c • p) x = (∑ i, pd i c x • p x i) + c x • flux p x := by
  simp [flux_eq, pd_smul hc hp, Finset.smul_sum, Finset.sum_add_distrib]

lemma listen_zero (K D : ℝ) (n : ℕ) (r : ℝ) (hd : 0 < D) :
    listen K D n r (0 : X → E) = 0 := by
  have s : Sound 0 (0 : X → E) := .zero
  have j := listen_add hd s s K n r
  rw [add_zero] at j; exact add_left_cancel (j.symm.trans (add_zero _).symm)

variable [CompleteSpace E]

lemma grad_listen (hd : 0 < D) (hf : Sound a f) (K : ℝ) (n : ℕ) (r : ℝ) :
    grad (listen K D n r f) = listen K D n r (grad f) := by
  funext x i
  change pd i _ x = _
  rw [pd_listen hd hf]
  exact congrFun (listen_map hd hf.grad (ContinuousLinearMap.proj i) K n r) x

lemma flux_listen (hd : 0 < D) (hp : Sound a p) (K : ℝ) (n : ℕ) (r : ℝ) :
    flux (listen K D n r p) = listen K D n r (flux p) := by
  unfold flux
  rw [grad_listen hd hp, listen_map hd hp.grad divFlux]

end

lemma Sound.both {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {t : ℝ} {f : X → E} {g : X → F}
    (hf : Sound t f) (hg : Sound t g)
    (L : E →L[ℝ] F →L[ℝ] G) : Sound t (fun x => L (f x) (g x)) :=
  hg.act (L.contDiff.comp hf.cd)

variable {I : Type} [Fintype I]
local notation "U" => (I → ℝ)

namespace Charge

def fieldEnergy (v : U) (p : Current U) : ℝ := strike p p + FCalc.dot v v

def flow (v : X → U) (g e : X → Current U) (x : X) : Current ℝ :=
  upstream (strike (g x + e x) (grad v x) + FCalc.dot (v x) (v x)) -
    (2:ℝ) • mark (g x) (pd 0 v x)

variable {v : X → I → ℝ} {g e : X → Current (I → ℝ)} {a : X → Mat 4 4} {t : ℝ}

lemma sound (hv : Sound t v) (hg : Sound t g) (he : Sound t e) :
    Sound t (flow v g e) :=
  ((((hg.add he).both hv.grad strike).add (hv.both hv FCalc.dot)).map upstream).sub
    ((hg.both (hv.pd 0) mark).smul _)

lemma flat (p : Current U) :
    strike (raise (eta 4) p) p - 2 * mark (raise (eta 4) p) (p 0) 0 = strike p p := by
  have s (i : Fin 4) : raise (eta 4) p i = if i=0 then -(p i) else p i := by
    simp [raise_apply, eta, Matrix.diagonal_apply, ite_smul]
  rw [show mark (raise (eta 4) p) (p 0) 0 = raise (eta 4) p 0 ⬝ᵥ p 0 from rfl]
  simp only [strike_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => p i ⬝ᵥ p i)]
  simp [s]; ring

lemma defect (x : X) :
    let d := g x - raise (eta 4) (grad v x)
    fieldEnergy (v x) (grad v x) - flow v g e x 0 =
      2 * mark d (pd 0 v x) 0 - strike (d + e x) (grad v x) := by
  have p := flat (grad v x)
  rw [show grad v x 0 = pd 0 v x by rfl] at p
  dsimp only [fieldEnergy, flow]
  simp only [Pi.sub_apply, upstream_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    map_sub, map_add, Pi.add_apply, sub_apply, add_apply]
  linarith only [p]

lemma balance (hv : Sound t v) (hg : Sound t g) (he : Sound t e)
    (eq : g = momentum a v + e)
    (x : X) (ha : DifferentiableAt ℝ a x) (hs : (a x).IsSymm) :
    flux (flow v g e) x =
      strike (raise (pd 0 a x) (grad v x) + (pd 0 e x + pd 0 e x)) (grad v x) +
        (FCalc.dot (pd 0 v x) (v x) + FCalc.dot (v x) (pd 0 v x)) -
        2 * FCalc.dot (flux g x) (pd 0 v x) := by
  have z := (hg.add he).both hv.grad strike
  have r := hv.both hv FCalc.dot
  have s := z.add r
  have m := hg.both (hv.pd 0) mark
  refine (flux_sub ((s.map upstream).diff (x := x)) ((m.smul 2).diff)).trans ?_
  rw [flux_upstream s.diff, pd_add z.diff r.diff, flux_scale,
    pd_bilinear _ (hg.add he).diff hv.grad.diff, pd_bilinear _ hv.diff hv.diff,
    pd_add hg.diff he.diff, flux_mark hg.diff (hv.pd 0).diff, grad_pd hv]
  have dg : pd 0 g x = (raise (pd 0 a x) (grad v x) + raise (a x) (pd 0 (grad v) x)) +
      pd 0 e x := by
    rw [eq]
    unfold momentum
    rw [pd_add (diff_bil raise ha hv.grad.diff) he.diff, pd_bilinear _ ha hv.grad.diff]
  rw [dg, Pi.add_apply, show g x = raise (a x) (grad v x) + e x from congrFun eq x,
    show flux g x ⬝ᵥ pd 0 v x = FCalc.dot _ _ from rfl, smul_eq_mul]
  simp only [map_add, add_apply]
  rw [strike_raise hs (pd 0 (grad v) x)]
  ring

lemma fieldEnergy_lower (v : U) (p : Current U) : ‖v‖ ^ 2 + ‖p‖ ^ 2 ≤ fieldEnergy v p := by
  have n (i : Fin 4) := Yard.norm_sq_dot (p i)
  have z (i : Fin 4) := (sq_nonneg _).trans (n i)
  have nn : 0 ≤ strike p p := by rw [strike_eq]; exact Finset.sum_nonneg fun _ _ => z _
  have le : ‖p‖ ≤ √(strike p p) := by
    rw [strike_eq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => Real.le_sqrt_of_sq_le ((n i).trans
      (Finset.single_le_sum (fun i _ => z i) (Finset.mem_univ i)))
  rw [add_comm]
  exact add_le_add ((Real.le_sqrt (norm_nonneg _) nn).mp le) (Yard.norm_sq_dot _)

lemma total (hv : Sound t v) {w : X → ℝ} (hw : Continuous w) :
    Integrable (fun x => w x ^ 2 * fieldEnergy (v x) (grad v x)) ∧
    wn w v ^ 2 + wn w (grad v) ^ 2 ≤
      ∫ x, w x ^ 2 * fieldEnergy (v x) (grad v x) := by
  have s : Sound t (fun x => fieldEnergy (v x) (grad v x)) :=
    (hv.grad.both hv.grad strike).add (hv.both hv FCalc.dot)
  rw [wn_sq hw hv.cd.continuous hv.cp, wn_sq hw hv.grad.cd.continuous hv.grad.cp]
  have i := wn_int hw hv.cd.continuous hv.cp
  have j := wn_int hw hv.grad.cd.continuous hv.grad.cp
  rw [← integral_add i j]
  have k := ((hw.pow 2).mul s.cd.continuous).integrable_of_hasCompactSupport
    (μ := volume) s.cp.mul_left
  refine ⟨k, integral_mono (i.add j) k ?_⟩
  intro x
  dsimp only
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add]
  exact mul_le_mul_of_nonneg_left (fieldEnergy_lower ..) (sq_nonneg _)

end Charge

namespace Yard

open Charge

variable {Y : Yard W} {v : Hy (X → I → ℝ)}

protected lemma Live.grad (h : Y.Live f) : Y.Live (grad f) :=
  h.mono fun s => s.grad

protected lemma Live.flux {f : Hy (X → Current E)} (h : Y.Live f) : Y.Live (flux f) :=
  h.mono fun s => s.flux

protected lemma Live.dt (h : Y.Live f) : Y.Live (pd 0 f) :=
  h.mono fun s => s.pd 0

private lemma Live.cost (h : Y.Live f) (hsize : Y.yn f ≲ A) :
    Major volume (fun x M => Y.weight x * ‖f x‖ ≲ M * A) := by
  majorize [h.major] with x M m
  ugrow [m, hsize]

private lemma flux_tail {J : Hy (X → Current ℝ)} (h : Y.Live J) (x : Hy X) :
    Ev (flux (Y.tail • J) x = -(Y.weight x ^ 2) * J x 0 + Y.tail x * flux J x) := by
  have p : Ev (∀ i, pd i Y.tail x = if i = 0 then -(Y.weight x ^ 2) else 0) := by
    exact ev_forall.mpr (Y.tail_pd x)
  filter_upwards [p, Y.tail_cd, h] with i p t s
  rw [flux_smul (t.differentiable (by decide) x) s.diff]
  simp [p]

private lemma energy_test {J : Hy (X → Current ℝ)}
    (hv : Y.Live v) (hj : Y.Live J)
    (small : Major volume (fun x M => Y.Window x →
      (Y.weight x ^ 2 * (fieldEnergy (v x) (grad v x) - J x 0) ≺₀ M^2*A^2) ∧
      Y.weight x ^ 2 * flux J x ≺₀ M^2*A^2 * Y.rate)) :
    (Y.yn v ≺₀ A) ∧ (Y.yn (grad v) ≺₀ A) := by
  let residual : Hy (X → ℝ) := fun x =>
    Y.weight x ^ 2 * fieldEnergy (v x) (grad v x) + flux (Y.tail • J) x
  have le : Ev (Y.yn v ^ 2 + Y.yn (grad v) ^ 2 ≤ ∫ x, residual x) := by
    have r : Loc Global 1 (Y.tail • J) := hj.loc.one.smul fun x _ =>
      Y.tail_cd.mono fun c => c.contDiffAt
    filter_upwards [hv, Y.fades, r.sm, r.cp, (r.flux_lower (m := 0) (by decide)).int] with
      i s w c k ri
    obtain ⟨z, m⟩ := total s w.cont
    unfold residual
    rw [integral_add z ri, integral_flux c k, add_zero]; exact m
  suffices (∫ x, residual x) ≺₀ A^2 by constructor <;> ugrow [this, le]
  apply Budget.little_base.mp
  apply GBound.lintegral_real
  apply gbound_major_one.mpr
  majorize [small] with x M m
  have e : Ev (residual x =
      Y.weight x ^ 2 * (fieldEnergy (v x) (grad v x) - J x 0) + Y.tail x * flux J x) := by
    filter_upwards [flux_tail hj x] with i k
    unfold residual; rw [k]; ring
  by_cases hz : Ev (Y.weight x = 0)
  · vgrow [e, hz, Y.tail_size x, Y.rate_pos]
  have nz := ev_not.mpr hz
  by_cases hx : Y.Window x
  · vgrow [e, nz, m hx, Y.tail_size x, Y.rate_pos]
  · have z : Ev (residual x = 0) := by
      filter_upwards [e, nz, hv.off hx, hv.grad.off hx, hj.off hx, hj.flux.off hx]
        with i e nz p q r s
      rw [e, p.resolve_left nz, q.resolve_left nz, r.resolve_left nz, s.resolve_left nz]
      simp [fieldEnergy]
    vgrow [z]

variable {a : Hy (X → Mat 4 4)}

/-- Weighted energy bootstrap on the short slab. Even though a
divergence error is allowed, only the error and its time derivative
must be controlled. -/
lemma absorb {g e : Hy (X → Current (I → ℝ))} (ha : Y.Patient a)
    (near : ∀ x : Hy X, Y.Window x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (hv : Y.Live v) (hg : Y.Live g) (he : Y.Live e)
    (eq : Ev (g = momentum a v + e))
    (gv : Y.yn v ≲ A) (gp : Y.yn (grad v) ≲ A)
    (ge : Y.yn e ≲ Y.tollTime * A)
    (gt : Y.yn (pd 0 e) ≲ W.K * Y.tollTime * A)
    (gf : Y.yn (flux g) ≲ A) :
    (Y.yn v ≺₀ A) ∧ (Y.yn (grad v) ≺₀ A) := by
  have hj : Y.Live (flow v g e) := by
    filter_upwards [hv, hg, he] with i p q s using sound p q s
  apply energy_test hv hj
  majorize [hv.cost gv, hv.grad.cost gp, he.cost ge, he.dt.cost gt, hg.flux.cost gf]
    with x M v0 p0 e0 t0 f0 hx
  have dt : ‖pd 0 v x‖ ≲ ‖grad v x‖ := by
    change ‖grad v x 0‖ ≲ _
    vgrow []
  obtain ⟨sym, close⟩ := near x hx
  constructor
  · let d : Hy (Current U) := g x - raise (eta 4) (grad v x)
    have de : Ev (d = raise (a x - eta 4) (grad v x) + e x) := by
      filter_upwards [eq] with i s
      unfold d; rw [s, Pi.add_apply, momentum, map_sub, sub_apply]
      abel
    have es : Y.weight x * ‖e x‖ ≺₀ M*A := by ugrow [e0, Y.toll_small, W.K_sub]
    have ds : Y.weight x * ‖d‖ ≺₀ M*A := by vgrow [de, close, es, p0]
    have bad : Ev (fieldEnergy (v x) (grad v x) - flow v g e x 0 =
        2 * mark d (pd 0 v x) 0 - strike (d + e x) (grad v x)) :=
      .of_forall (defect x)
    vgrow [bad, ds, es, dt, p0]
  · have z : Ev (flux (flow v g e) x =
        strike (raise (pd 0 a x) (grad v x) + (pd 0 e x + pd 0 e x)) (grad v x) +
          (FCalc.dot (pd 0 v x) (v x) + FCalc.dot (v x) (pd 0 v x)) -
          2 * FCalc.dot (flux g x) (pd 0 v x)) := by
      filter_upwards [hv, hg, he, eq, ha.cd, sym] with i p q s l c u
      exact Charge.balance p q s l x (c.differentiable (by decide) x) u
    vgrow [z, p0, v0, t0, f0, dt, (ha.dt.mag hx).value, Y.balance, Y.rate_big]

lemma Patient.map (h : Y.Patient f) (L : E →L[ℝ] F) :
    Y.Patient (fun x => L (f x)) where
  cd := h.cd.mono fun c => L.contDiff.comp c
  mag hx := (h.mag hx).map L

lemma hear_act [CompleteSpace E] [CompleteSpace F]
    {L : Hy (X → E →L[ℝ] F)}
    (h : Y.Patient L) (hf : Y.Hears f A) {r : ℝ} (hr : Phase r) :
    Y.yn (Y.hear r (act L f)) ≲ A := by
  have s := hf.live.hear_live r
  have le : Ev (Y.yn (Y.hear r (act L f)) ≤
      Y.yn (Y.clash r L f) + Y.yn (act L (Y.hear r f))) := by
    filter_upwards [s.act h, hf.live.clash_live r h, Y.fades] with i p q w
    have k := w.add q p
    rw [clash, hear, listenError, sub_add_cancel] at k
    exact k
  ugrow [le, (hear_comm h hf r).1, h.op s, hf.bound hr, Y.toll_small, W.K_sub,
    Y.yn_nn (Y.hear r (act L f))]

variable {f : Hy (X → I → ℝ)}
variable {b₁ : Hy (X → Current (I → ℝ) →L[ℝ] (I → ℝ))}
variable {c : Hy (X → (I → ℝ) →L[ℝ] (I → ℝ))}

/-- The slow equation on the listening slab. -/
abbrev Equation (Y : Yard W) (a : Hy (X → Mat 4 4))
    (b : Hy (X → Current (I → ℝ) →L[ℝ] (I → ℝ)))
    (c : Hy (X → (I → ℝ) →L[ℝ] (I → ℝ))) (v f : Hy (X → I → ℝ)) :=
  Ev (Past Y.stop (flux (momentum a v) + ((act b (grad v) + act c v) + f)) 0)

private lemma sum_le {t D : ℝ} (hd : 0 < D) (K : ℝ) (n : ℕ) (r : ℝ)
    {m : X → Current E} {u v z : X → E} {w : X → ℝ}
    {T : ℝ} (hw : Fades w) (e : Ends w T)
    [CompleteSpace E] (hm : Sound t m) (hu : Sound t u) (hv : Sound t v) (hz : Sound t z)
    (h : Past T (flux m + ((u+v)+z)) 0) :
    wn w (flux (listen K D n r m)) ≤
      wn w (listen K D n r u) + wn w (listen K D n r v) + wn w (listen K D n r z) := by
  have q := h.listen hd K n r
  rw [listen_add hd hm.flux ((hu.add hv).add hz), listen_add hd (hu.add hv) hz,
    listen_add hd hu hv, listen_zero _ _ _ _ hd] at q
  rw [flux_listen hd hm]
  have p := hu.listen hd K n r
  have l := hv.listen hd K n r
  have s := hz.listen hd K n r
  calc
    _ ≤ wn w (listen K D n r u + listen K D n r v + listen K D n r z) := by
      have k := hw.sub ((hm.flux.listen hd K n r).add ((p.add l).add s)) ((p.add l).add s)
      rwa [add_sub_cancel_right, e.congr q, wn_zero, zero_add] at k
    _ ≤ _ := (hw.add (p.add l) s).trans (add_le_add (hw.add p l) le_rfl)

private lemma gain (ha : Y.Patient a)
    (near : ∀ x : Hy X, Y.Window x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (hb : Y.Patient b₁) (hc : Y.Patient c)
    (eqn : Y.Equation a b₁ c v f)
    (hv : Y.Hears v A) (hp : Y.Hears (grad v) A)
    (hf : Y.Live f) {r : ℝ} (hr : Phase r)
    (tiny : Y.yn (Y.hear r f) ≲ A) :
    (Y.yn (Y.hear r v) ≺₀ A) ∧ (Y.yn (Y.hear r (grad v)) ≺₀ A) := by
  have h := ha.map (raise (I := I))
  have hm : Y.Live (momentum a v) := hp.live.act h
  have le : Ev (Y.yn (flux (Y.hear r (momentum a v))) ≤
      Y.yn (Y.hear r (act b₁ (grad v))) + Y.yn (Y.hear r (act c v)) + Y.yn (Y.hear r f)) := by
    filter_upwards [Y.width_pos, Y.fades, Y.ends, hm, hp.live.act hb, hv.live.act hc, hf, eqn]
      with i d w e m u v z p
    exact sum_le d _ _ _ w e m u v z p
  have gf : Y.yn (flux (Y.hear r (momentum a v))) ≲ A := by
    ugrow [le, hear_act hb hp hr, hear_act hc hv hr, tiny,
      Y.yn_nn (flux (Y.hear r (momentum a v)))]
  have eg : Ev (grad (Y.hear r v) = Y.hear r (grad v)) := by
    filter_upwards [Y.width_pos, hv.live] with i d s using grad_listen d s ..
  have eg' : Ev (Y.yn (grad (Y.hear r v)) = Y.yn (Y.hear r (grad v))) :=
    eg.mono fun e => congrArg _ e
  have k := hear_comm h hp r
  have eq : Ev (Y.hear r (momentum a v) =
      momentum a (Y.hear r v) + Y.clash r (fun x => raise (a x)) (grad v)) := by
    filter_upwards [eg] with i t
    unfold momentum
    rw [t]
    exact (add_sub_cancel ..).symm
  obtain ⟨p, q⟩ := absorb ha near (hv.live.hear_live r) (hm.hear_live r)
    (hp.live.clash_live r h) eq (hv.bound hr) (by ugrow [eg', hp.bound hr]) k.1 k.2 gf
  exact ⟨p, by ugrow [eg', q]⟩

lemma unheard (ha : Y.Patient a)
    (near : ∀ x : Hy X, Y.Window x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (hb : Y.Patient b₁) (hc : Y.Patient c)
    (eqn : Y.Equation a b₁ c v f) (hv : Y.Live v)
    (pv : Y.yn v ≲[W.poly] 1) (pp : Y.yn (grad v) ≲[W.poly] 1)
    (hf : Y.Live f)
    (tiny : ∀ r : ℝ, Y.yn (Y.hear r f) ≺[W.poly] 1) :
    ∀ r : ℝ, Phase r → Y.yn (Y.hear r v) ≺[W.poly] 1 := by
  let cost (r : ℝ) : Hy ℝ :=
    |Y.yn (Y.hear r v)| + |Y.yn (Y.hear r (grad v))|
  let total : Hy ℝ := cost 0 + cost (π/2)
  suffices total ≺[W.poly] 1 by
    unfold total cost at this
    rintro r (rfl|rfl) <;> ugrow [this]
  intro bad
  have u : Y.Hears v total :=
    ⟨hv, by ugrow [bad, pv], by unfold total cost; ugrow [], by unfold total cost; ugrow []⟩
  have p : Y.Hears (grad v) total :=
    ⟨hv.grad, by ugrow [bad, pp], by unfold total cost; ugrow [], by unfold total cost; ugrow []⟩
  have step (r : ℝ) (hr : Phase r) : cost r ≺₀ total := by
    have k := gain ha near hb hc eqn u p hf hr (by ugrow [tiny r, bad])
    unfold cost
    ugrow [k]
  exact (show total ≺ total by
    change cost 0 + cost (π/2) ≺ total
    ugrow [bad, step _ (.inl rfl), step _ (.inr rfl)]) (by ugrow [])

lemma gap (ha : Y.Patient a)
    (near : ∀ x : Hy X, Y.Window x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (hb : Y.Patient b₁) (hc : Y.Patient c)
    (eqn : Y.Equation a b₁ c v f) (hv : Y.Live v)
    (pv : Y.yn v ≲[W.poly] 1) (pp : Y.yn (grad v) ≲[W.poly] 1)
    (hf : Y.Live f)
    (tiny : ∀ r : ℝ, Y.yn (Y.hear r f) ≺[W.poly] 1) :
    Y.Dip v :=
  hv.dip (unheard ha near hb hc eqn hv pv pp hf tiny)

/-! ### Localizing the coefficients -/

lemma mask (hv : Y.Local v) :
    ∃ m : Hy (X → ℝ), Y.Local m ∧ Y.Patient m ∧
      ∀ x : Hy X, Active v x → Ev (m =ᶠ[𝓝 x] fun _ => 1) := by
  obtain ⟨L, pos, lim⟩ := hv.confined
  let d : Hy ℝ := 4*(L+1)*Y.δ
  have size : d ≐ Y.δ := by unfold d; ugrow [pos]
  have p : Ev (0 < d) := by unfold d; ugrow [pos, Y.pos]
  have loc := disk_local p (show d ≲ Y.δ from size.1)
  refine ⟨disk d, loc, ⟨loc.sm, ?_⟩, ?_⟩
  · intro x hx
    have sh := shell_est (W := W) p (by ugrow [size, W.K_sub, Y.facts]) x
    have raw : Clear W x 1 (fun y => 1 - shell d y) := by jgrow [sh]
    refine Magnify.local_eq (u := fun y => 1 - shell d y) raw ?_
    filter_upwards [hx, p, Y.pos] with i h p s
    have t : |x 0| < d := by
      unfold start stop at h; unfold d; rw [abs_lt]; constructor <;> nlinarith
    filter_upwards [mid_germ p t] with y e
    rw [disk, e, one_mul]
  · intro x hx
    filter_upwards [lim, hx, p, Y.pos] with i l s p q
    refine disk_germ p ((l x s).trans_lt ?_)
    unfold d; nlinarith

def backdrop (k : E) (m : X → ℝ) (f : X → E) (x : X) :=
  k + m x • (f x - k)

lemma backdrop_germ {m : X → ℝ} {x : X} (k : E) (f : X → E)
    (h : m =ᶠ[𝓝 x] fun _ => 1) :
    backdrop k m f =ᶠ[𝓝 x] f := by
  filter_upwards [h] with y e
  rw [backdrop, e, one_smul, add_sub_cancel]

variable {m : Hy (X → ℝ)}

lemma backdrop_patient (loc : Y.Local m) (pm : Y.Patient m)
    (k : E) {f : Hy (X → E)} (mag : ∀ x : Hy X, Y.Here x → Clear W x 1 f) :
    Y.Patient (backdrop k m f) where
  cd := by
    have w : Y.Local (fun x => m x • (f x - k)) := loc.over
      (fun x hx => by
        filter_upwards [(mag x (loc.loc hx)).smAt, loc.cd x] with _ s r
        exact r.smul (s.sub contDiffAt_const))
      (fun _ hx => by filter_upwards [hush hx] with _ e; rw [e, zero_smul])
    exact w.sm.mono fun s => contDiff_const.add s
  mag {x} hx := by
    by_cases h : Active m x
    · unfold backdrop
      jgrow [pm.mag hx, mag x (loc.loc h)]
    · refine Magnify.local_eq (u := fun _ => k) (by jgrow []) ?_
      filter_upwards [quiet h] with i q
      filter_upwards [q] with y e
      simp [backdrop, e]

lemma backdrop_near (loc : Y.Local m) (pm : Y.Patient m)
    (near : ∀ x : Hy X, Y.Here x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (x : Hy X) (hx : Y.Window x) :
    Ev (backdrop (eta 4) m a x).IsSymm ∧ ‖backdrop (eta 4) m a x - eta 4‖ ≺ 1 := by
  have hs : (eta 4).IsSymm := Matrix.isSymm_diagonal _
  simp only [backdrop, add_sub_cancel_left]
  by_cases h : Active m x
  · obtain ⟨s, p⟩ := near x (loc.loc h)
    refine ⟨s.mono fun t => hs.add ((t.sub hs).smul _), ?_⟩
    vgrow [p, (pm.mag hx).value]
  · constructor
    · filter_upwards [hush h] with i e; rwa [e, zero_smul, add_zero]
    · vgrow [hush h]

variable [DecidableEq I] {b : Hy (X → Drift I)} {c : Hy (X → Square I)}

lemma backdrop_eq
    (one : ∀ x : Hy X, Active v x → Ev (m =ᶠ[𝓝 x] fun _ => 1)) :
    Ev (wc (divergenceForm (backdrop (eta 4) m a) (backdrop 0 m b) (backdrop 0 m c)) v =
      wc (divergenceForm a b c) v) := by
  suffices Ev (∀ x,
      wc (divergenceForm (backdrop (eta 4) m a) (backdrop 0 m b) (backdrop 0 m c)) v x =
      wc (divergenceForm a b c) v x) from this.mono fun p => funext p
  refine ev_forall.mpr fun x => ?_
  by_cases h : Active v x
  · filter_upwards [one x h] with i q
    have ea := backdrop_germ (eta 4) a q
    have eg : grad (backdrop (eta 4) m a) x = grad a x :=
      funext fun _ => ea.pd_eq
    unfold wc divergenceForm
    rw [eg, ea.self_of_nhds, (backdrop_germ 0 b q).self_of_nhds,
      (backdrop_germ 0 c q).self_of_nhds]
  · filter_upwards [quiet_wc h (divergenceForm a b c),
      quiet_wc h (divergenceForm (backdrop (eta 4) m a) (backdrop 0 m b) (backdrop 0 m c))]
      with i r s using s.trans r.symm

lemma equation (ha : Y.Patient a) (hv : Y.Live v)
    (eqn : Ev (Past Y.stop (wc (divergenceForm a b c) v) f)) :
    Y.Equation a (fun x => advect (b x)) (fun x => FCalc.mulVec (c x)) v f := by
  unfold Equation
  filter_upwards [ha.cd, hv, eqn] with i s p e
  intro x hx
  simp only [Pi.add_apply, ← e x hx, divergence_eq (s.differentiable (by decide) x)
    (p.cd.contDiffAt.of_le (by decide)), ← add_assoc]
  exact add_neg_cancel _

lemma yn_poly {f : Hy (X → E)} (cen : Y.Center) (hf : Y.Forward f)
    (poly : RingMajor W fun x M => Y.Here x → ‖f x‖ ≲[W.poly] M) :
    Y.yn f ≲[W.poly] 1 := by
  apply (live cen hf).bound
  majorize [poly] with x M k wx
  by_cases hx : Y.Here x
  · ugrow [Y.weight_le (ev_and.mp wx).1, k hx, hx.rr_poly, rr_size W x]
  · vgrow [hf.home.off hx]

lemma local_gap
    (ma : ∀ x : Hy X, Y.Here x → Clear W x 1 a)
    (near : ∀ x : Hy X, Y.Here x → Ev (a x).IsSymm ∧ ‖a x - eta 4‖ ≺ 1)
    (mb : ∀ x : Hy X, Y.Here x → Clear W x 1 b)
    (mc : ∀ x : Hy X, Y.Here x → Clear W x 1 c)
    (cen : Y.Center)
    (hf : Y.Forward f) (par : Y.Repeats f) (poly : dn W f ≲[W.poly] 1)
    (hv : Y.Returns (divergenceForm a b c) f v) :
    Y.Dip v := by
  obtain ⟨m, loc, pm, one⟩ := mask hv.loc.home
  have ha := backdrop_patient loc pm (eta 4) ma
  have hb := (backdrop_patient loc pm 0 mb).map advect
  have hc := (backdrop_patient loc pm 0 mc).map FCalc.mulVec
  have lv := live cen hv.loc
  have lf := live cen hf
  refine gap ha (backdrop_near loc pm near) hb hc (equation ha lv ?_) lv ?_ ?_ lf ?_
  · filter_upwards [backdrop_eq (a := a) (b := b) (c := c) one, hv.eqn, Y.pos] with i e q p
    rw [e]
    exact fun x hx => q x (by unfold stop at hx; linarith only [p, hx])
  · apply yn_poly cen hv.loc
    ring_maj [hv.bound] with x M k _
    ugrow [k, poly, W.sub_le]
  · apply yn_poly cen hv.loc.grad
    ring_maj [hv.bound] with x M k hx
    ugrow [k, poly, W.sub_le, hx.rr_poly]
  · refine fun r => par.suppressed lf (inside hf.home) (yn_poly cen hf ?_) r
    ring_maj [hf.d_major W] with x M k hx
    ugrow [k, poly, hx.rr_poly]

end Yard

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {C : Context P I} {Y : Yard W} {D : Rig W C} {α : Hy ℝ}

/-- A return of the slow inverse on repeating input has the dip:
its product with each quadrature of the first harmonic has a small
time primitive up to negligible errors. -/
theorem Venue.dip [DecidableEq I] (venue : Venue Y D α) {f v : Hy (X → I → ℝ)}
    (hf : Y.Forward f) (par : Y.Repeats f) (poly : dn W f ≲[W.poly] 1)
    (hv : Y.Returns (D.slow α) f v) :
    Y.Dip v := by
  unfold Rig.slow at hv
  refine Yard.local_gap (fun _ h => (venue.point h).metric_clear) ?_
    (fun _ h => (venue.point h).drift_est) (fun _ h => (venue.point h).potential_est)
    venue.center hf par poly hv
  intro x hx
  have k := venue.slow_motor x hx
  exact ⟨k.symm, by ugrow [k.a0, W.a_pos, W.a_sub, hx.rr_le, Y.small]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
