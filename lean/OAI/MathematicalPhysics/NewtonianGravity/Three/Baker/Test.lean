module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Trace
import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch.Clip
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.Three.NC

/-!
# Threshold tester (Block CJ)

We now prove `thresholdTheorem`, constructing a virtual word that
conditionally implements an elementary gate with two prescribed
coefficients (for the two sides of a test). See the exact statement
in `Trace`, including complex-domain and NC requirements.

Correspondence with “Testing a coordinate without losing its value”
and `CJ:tests`:

* This is the part needed of `CJ:tests` (i), not its full generality.
  As in the paper we include lifts with action. We prove ideal trace
  bounds directly for composition — not here the final shadowing
  statement with the actual gates.
* `Selector`: we use the manuscript's exact shear identities to
  operate with the second pair occupied. Cubic polarization implements
  products. A scale changing by a fixed factor per recursion level
  controls all driver values. We use a simple recursive family of
  selector polynomials, majority iterations, instead of Chebyshev.
* The main idea of testing is the manuscript's: widen a possibly
  inverse-power-of-L gap by reversible stretching (while staying
  small), act conditionally on a different pair using a selector
  now that there is a wide gap, then undo. In place of the specific
  interpolating flow and splitting we use a discrete stretch. A
  kick with restoring or repelling force (linear) would be easy by a shear
  on the tested pair. We need a repelling force linear near the
  origin but clipped outside. So we use the second pair and the
  exact synthesis from `Selector` to realize a clipped repulsion
  (and restore the second pair). The stretch is then a sequence
  of such kicks alternating with drifts. The only approximation
  defect in our trace (`idle` ghost step) is at full stretch,
  correcting the selector on a clear input.
* We don't require part (ii), the ratio chart: the CJ implementation
  reads both operands before and after sensor. Thus no need for
  time-dependent changes of coordinates either.
* We allow quasipolynomial in n (`n ≍ log L`) rather than polynomial
  in n for some ranges and costs; still subpower of L. We keep the
  logarithmic depth recursive words; large elementary coefficients
  can later be subdivided and schedules still generated in random
  access.

More specifically, see `Clip` for the invariant along the discrete
stretch and the estimates on the selector. Write u for the tested
coordinate, y = u/R the scaled position, p the similarly scaled
conjugate momentum. Take R large enough that the initial position
relative to threshold is small after scaling. We choose a potential

  `R² (-y² + (y-1)² S((y-1)/W) + (-y-1)² S((-y-1)/W)) / 4`

with S the majority selector. Then the kick in p is
`clip(y)/2`, where `clip` is approximately y in the inner region
and saturates outside (near ±1). W leaves room for growth in the
positions. Initially shear y to put the tested difference exactly
on the growing component y+p; in the linear kick-drift this component
doubles and the stable one halves. This gives widening even with
the small error from clipping in the inner region. Once sufficiently
clear of zero, gain persists and saturation keeps coordinates bounded.
The invariant works in tiny complex tubes; the transition region of
the clip, where we take a loss factor for imaginary parts, need be
accounted for only once.

All of this works in either orientation of either pair. It leaves
the thresholds, coefficients and other non-asymptotic data arbitrary
within explicit bounds. It is pointwise and uses an input-domain
premise instead of keeping track of omitted strips of measure.

## Reversible stretching

Integration of the exact selector synthesis and the clip estimates.
The result will be a lift and a realization stretching a gap in
pair `a`. They can use the other pair `b` for workspace even
though it is occupied. In fact the lift will commute with any of
our target-flavor gates on `b`.

We work with a finite set of parameter inequalities; these
will later be checked asymptotically.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC

variable {d : ℕ}

structure Plan where
  T : ℕ
  s : ℕ
  r : RawQ
  w : RawQ
  scale : RawQ

namespace Plan

def R (p : Plan) : ℝ := p.r.toRat
def W (p : Plan) : ℝ := p.w.toRat
def A (p : Plan) : ℝ := ‖cx p.scale‖

def m (p : Plan) : ℕ := turns p.s
def allowance (p : Plan) : ℝ := p.R / 1000
def separation (p : Plan) : ℝ := 3 / 2 ^ p.T * p.R

structure Valid (p : Plan) (n : ℕ) (B : ℝ) : Prop where
  big : 1000 ≤ p.R
  runway : Runway p.T p.s p.W
  scale : (p.R * p.W) ^ (2 : ℕ) ≤ p.A
  room : (ratio : ℝ) ^ (p.m + 2) * p.A ≤ B
  error : 100 * err p.s * p.A ^ (5 : ℕ) ≤ eps n

theorem cx_r (p : Plan) : cx p.r = p.R :=
  (Complex.ofReal_ratCast _).symm

theorem cx_w (p : Plan) : cx p.w = p.W :=
  (Complex.ofReal_ratCast _).symm

open Complex

variable {p : Plan} {n : ℕ} {B : ℝ}

namespace Valid
variable (h : p.Valid n B)
include h

theorem r_pos : 0 < p.R := by est [h.big]

theorem r_ne : (p.R : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.r_pos.ne'

theorem norm_r : ‖(p.R : ℂ)‖ = p.R :=
  (norm_real _).trans (Real.norm_of_nonneg h.r_pos.le)

theorem w_large : 1 ≤ p.W := by est [h.runway.width]

theorem w_ne : (p.W : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (by est [h.w_large])

theorem norm_w : ‖(p.W : ℂ)‖ = p.W :=
  (norm_real _).trans (Real.norm_of_nonneg (by est [h.w_large]))

theorem total : p.R * p.W ≤ p.A := by est [h.big, h.w_large, h.scale]

theorem a_large : p.R ≤ p.A := by est [h.big, h.w_large, h.total]

theorem cap : ratio * p.A ≤ B := by
  apply le_trans _ h.room
  have ha : 0 ≤ p.A := norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by est [eight_le_ratio]) (by omega)) ha

theorem bound : p.A ≤ B := by est [h.cap, eight_le_ratio, h.a_large, h.big]

theorem one : 1 ≤ p.A := by est [h.a_large, h.big]

end Valid

def normed (p : Plan) (u : ℂ) : ℂ := u / p.R

def arena (p : Plan) : Set ℂ := {u | Fits p.s p.W (p.normed u)}

theorem Valid.arena_bound (h : p.Valid n B) {u : ℂ} (hu : u ∈ p.arena) :
    ‖u‖ ≤ p.A := by
  have he := Fits.size hu
  rw [normed, norm_div, h.norm_r] at he
  est [he, h.total, h.r_pos]

def frame (h : p.Valid n B) (a : Axis d) : Frame d where
  n := n
  B := B
  a := a
  U := p.arena
  A := p.scale
  large := h.one
  safe _ := h.arena_bound
  cap := h.cap

/-! ### The three selectors -/

def center (p : Plan) : Aff := (1 / p.r / p.w, 0)
def upper (p : Plan) : Aff := (p.center.1, -(1 / p.w))
def lower (p : Plan) : Aff := (-p.center.1, p.upper.2)

theorem center_arg (p : Plan) (u : ℂ) :
    cx p.center.1 * u + cx p.center.2 = p.normed u / p.W := by
  simp only [center, cx_div, cx_one, cx_r, cx_w, cx_zero, normed]
  ring

theorem upper_arg (p : Plan) (u : ℂ) :
    cx p.upper.1 * u + cx p.upper.2 = (p.normed u - 1) / p.W := by
  simp only [upper, center, cx_div, cx_one, cx_r, cx_w, cx_neg, normed]
  ring

theorem lower_arg (p : Plan) (u : ℂ) :
    cx p.lower.1 * u + cx p.lower.2 = (-p.normed u - 1) / p.W := by
  simp only [lower, upper, center, cx_div, cx_one, cx_r, cx_w, cx_neg, normed]
  ring

private theorem safe_of {l : Aff} (hs : ‖cx l.1‖ ≤ 1) (ho : ‖cx l.2‖ ≤ 1)
    (ha : ∀ u ∈ p.arena, Admits p.s (cx l.1 * u + cx l.2)) :
    Safe p.arena l p.m where
  slope := hs
  offset := ho
  iter i hi u hu := by
    rw [round_apply l u _ rfl]
    exact ((ha u hu).bounds hi).1

namespace Valid
variable (h : p.Valid n B)
include h

theorem center_safe : Safe p.arena p.center p.m := by
  apply safe_of
  · simp only [center, cx_div, cx_one, cx_r, cx_w, norm_div, norm_one, h.norm_r, h.norm_w]
    est [h.big, h.w_large]
  · simp [center]
  · intro u hu
    rw [center_arg]
    exact Fits.center hu

theorem upper_safe : Safe p.arena p.upper p.m := by
  apply safe_of (l := p.upper) h.center_safe.slope
  · simp only [upper, cx_div, cx_one, cx_w, cx_neg, norm_neg, norm_div, norm_one, h.norm_w]
    est [h.w_large]
  · intro u hu
    rw [upper_arg]
    exact Fits.edge hu

theorem lower_safe : Safe p.arena p.lower p.m := by
  apply safe_of (l := p.lower) _ h.upper_safe.offset
  · intro u hu
    rw [lower_arg]
    exact (Fits.neg hu).edge
  · simp only [lower, cx_neg, norm_neg]
    exact h.center_safe.slope

end Valid

/-! ### Kicks and drifts -/

variable {a b : Axis d}

def Work (p : Plan) (b : Axis d) (z : Phase d) : Prop :=
  ∀ i : Axis d, i.pair = b.pair → ‖z i‖ ≤ p.A

def Position (p : Plan) (a : Axis d) (z : Phase d) : ℂ := p.normed (z a)

def Momentum (p : Plan) (a : Axis d) (z : Phase d) : ℂ :=
  (mate a).sign * z (mate a) / p.R

theorem Valid.norm_momentum (h : p.Valid n B) (a : Axis d) (z : Phase d) :
    ‖p.Momentum a z‖ = ‖z (mate a)‖ / p.R := by
  rw [Momentum, norm_div, norm_mul, Axis.norm_sign, one_mul, h.norm_r]

theorem Valid.im_momentum (h : p.Valid n B) (a : Axis d) (z : Phase d) :
    |(p.Momentum a z).im| = |(z (mate a)).im| / p.R := by
  rw [Momentum, div_ofReal_im, abs_div, abs_of_pos h.r_pos]
  cases mate a <;> simp [Axis.sign]

section
variable (e : a.pair ≠ b.pair) (f : Germ) (z : Phase d)

/-- Shear in the driving coordinate alone. -/
def solo (e : a.pair ≠ b.pair) (f : Germ) : Lift d ℂ := iso e (single f)

theorem solo_add (g : Germ) : solo e (f + g) = solo e g * solo e f := by
  rw [solo, single_add, iso_add]; rfl

theorem solo_comm (fl : Flavor) (t : ℂ) : Commute (solo e f) ((fl.shape b).lift t) := by
  rw [← flavored_cn e]
  exact iso_comm ..

theorem solo_driver : (solo e f).f z a = z a := iso_first ..

theorem solo_mate :
    (solo e f).f z (mate a) = z (mate a) + (f (z a)).2 * a.sign := by
  rw [solo, single_right]
  exact iso_mate ..

theorem solo_work (h : p.Work b z) : p.Work b ((solo e f).f z) := by
  intro i hi
  have hai : a.pair ≠ i.pair := hi.symm ▸ e
  simp only [solo, iso_f, flow, grad, single, zero_smul, add_zero, Pi.add_apply,
    Pi.smul_apply, Axis.vec_of_ne hai, smul_zero]
  exact h i hi

theorem solo_box (p : Plan) :
    Set.MapsTo (solo e f).f (Box a p.arena b.pair p.A) (Box a p.arena b.pair p.A) :=
  fun z hz => ⟨by rw [solo_driver]; exact hz.1, solo_work e f z hz.2⟩

theorem solo_lin (t : ℂ) : solo e (sc t idG) = (Shape.lin a).lift t := by
  rw [solo, single_right, iso_lin]

theorem solo_quad (t : ℂ) : solo e (sc t halfSq) = (Shape.quad a).lift t := by
  rw [solo, single_right, iso_quad]

theorem across (e : a.pair ≠ b.pair) : (mate a).pair ≠ b.pair := (other e.symm).symm

theorem drift_pos :
    (solo (across e) f).f z a = z a + (f (z (mate a))).2 * (mate a).sign := by
  have := solo_mate (across e) f z
  rwa [mate_mate] at this

variable {D : Set (Phase d)}

theorem trace_lin (t : RawQ) (ht : ‖cx t‖ ≤ B) (hd : ∀ z ∈ D, ‖z a‖ ≤ B) :
    Trace n B D [(.lin a, t)] (solo e (sc (cx t) idG)) := by
  rw [solo_lin]
  exact .step (by rwa [← norm_cx]) fun z hz i hi =>
    (Finset.mem_singleton.mp hi : i = a).symm ▸ hd z hz

theorem trace_quad (t : RawQ) (ht : ‖cx t‖ ≤ B) (hd : ∀ z ∈ D, ‖z a‖ ≤ B) :
    Trace n B D [(.quad a, t)] (solo e (sc (cx t) halfSq)) := by
  rw [solo_quad]
  exact .step (by rwa [← norm_cx]) fun z hz i hi =>
    (Finset.mem_singleton.mp hi : i = a).symm ▸ hd z hz

end

/-! ### Kick construction -/

def weight (p : Plan) : RawQ := (p.r * p.w) * (p.r * p.w) / 4

def kick (p : Plan) : Germ :=
  sc (-1 / 2) halfSq + edge p.upper p.m p.weight + edge p.lower p.m p.weight

def kickWord (p : Plan) (a b : Axis d) : Word d :=
  [(.quad a, -1 / 2)] ++ edgeWord a b p.upper p.m p.scale p.weight ++
    edgeWord a b p.lower p.m p.scale p.weight

theorem cx_weight (p : Plan) :
    cx p.weight = ((p.R : ℂ) * p.W) ^ (2 : ℕ) / 4 := by
  rw [weight, cx_div, cx_mul, cx_mul, cx_r, cx_w, cx_ofNat, sq]

namespace Valid
variable (h : p.Valid n B)
include h

theorem weight_bound : ‖cx p.weight‖ ≤ p.A := by
  rw [cx_weight, norm_div, norm_ofNat, norm_pow, norm_mul, h.norm_r, h.norm_w]
  est [h.scale]

theorem kick_slope (u : ℂ) : -(p.kick u).2 / p.R = clip p.s p.W (p.normed u) / 2 := by
  rw [kick]
  simp only [Pi.add_apply, Prod.snd_add, sc, halfSq]
  rw [m, edge_slope p.upper u _ (upper_arg ..), edge_slope p.lower u _ (lower_arg ..),
    cx_weight, clip, tailTerm, tailTerm]
  generalize adjustment _ ((p.normed u - 1) / p.W) = v
  generalize adjustment _ ((-p.normed u - 1) / p.W) = w
  simp only [lower, upper, center, normed, cx_div, cx_one, cx_r, cx_w, cx_neg]
  field_simp [h.r_ne, h.w_ne]
  ring

theorem kick_momentum (e : a.pair ≠ b.pair) (z : Phase d) :
    p.Momentum a ((solo e p.kick).f z) =
      p.Momentum a z + clip p.s p.W (p.Position a z) / 2 := by
  rw [Position, ← h.kick_slope, Momentum, Momentum, solo_mate, mul_add, add_div]
  congr 2
  rw [sign_mate, neg_mul, mul_left_comm, sign_mul_self, mul_one]

theorem kick_trace (e : a.pair ≠ b.pair) :
    Trace n B (Box a p.arena b.pair p.A) (p.kickWord a b) (solo e p.kick) := by
  let D := Box a p.arena b.pair p.A
  have ht := trace_quad (n := n) (B := B) (D := D) e (-1 / 2)
    (by simp only [cx_div, cx_neg, cx_one, cx_ofNat, norm_div, norm_neg, norm_one, norm_ofNat]
        est [h.one, h.bound])
    (fun z hz => (h.arena_bound hz.1).trans h.bound)
  have hu := edge_trace (p := frame h a) h.upper_safe h.room e _ h.weight_bound
  have hl := edge_trace (p := frame h a) h.lower_safe h.room e _ h.weight_bound
  rw [cx_div, cx_neg, cx_one, cx_ofNat] at ht
  rw [kickWord, kick, solo_add]
  refine Trace.trans (E := D) ?_ hl (solo_box ..)
  rw [solo_add]
  exact ht.trans hu (solo_box ..)

end Valid

/-! ### The invariant on actual coordinates -/

def face (bit : Bool) (x : ℂ) := if bit then x else -x

theorem norm_face (bit : Bool) (x : ℂ) : ‖face bit x‖ = ‖x‖ := by
  cases bit
  · exact norm_neg _
  · rfl

theorem im_face (bit : Bool) (x : ℂ) : |(face bit x).im| = |x.im| := by
  cases bit
  · exact abs_neg _
  · rfl

theorem face_add (bit : Bool) (x y : ℂ) : face bit (x + y) = face bit x + face bit y := by
  cases bit
  · exact neg_add _ _
  · rfl

theorem face_clip (bit : Bool) (s : ℕ) (W : ℝ) (x : ℂ) :
    face bit (clip s W x / 2) = clip s W (face bit x) / 2 := by
  cases bit
  · change -_ = clip s W (-x) / 2
    rw [clip_odd, neg_div]
  · rfl

structure Air (p : Plan) (a b : Axis d) (bit : Bool) (i : ℕ) (z : Phase d) : Prop where
  work : p.Work b z
  flying : Flying p.T p.s i (face bit (p.Position a z)) (face bit (p.Momentum a z))

theorem Air.box (h : p.Valid n B) {bit : Bool} {i : ℕ} (hi : i ≤ p.T) {z : Phase d}
    (hz : p.Air a b bit i z) :
    z ∈ Box a p.arena b.pair p.A := by
  refine ⟨?_, hz.work⟩
  have hf := hz.flying.fits h.runway hi
  cases bit
  · change Fits _ _ (-_) at hf
    change Fits p.s p.W (p.Position a z)
    simpa only [neg_neg] using hf.neg
  · exact hf

def strokeWord (p : Plan) (a b : Axis d) : Word d :=
  p.kickWord a b ++ [(.quad (mate a), 1)]

def drift (e : a.pair ≠ b.pair) : Lift d ℂ :=
  solo (across e) (sc 1 halfSq)

theorem drift_momentum (p : Plan) (e : a.pair ≠ b.pair) (z : Phase d) :
    p.Momentum a ((drift e).f z) = p.Momentum a z := by
  rw [Momentum, drift, solo_driver]; rfl

theorem drift_position (p : Plan) (e : a.pair ≠ b.pair) (z : Phase d) :
    p.Position a ((drift e).f z) = p.Position a z + p.Momentum a z := by
  rw [Position, normed, drift, drift_pos e, add_div]
  simp only [Position, normed, sc, halfSq, one_mul, Momentum]
  rw [mul_comm]

def stroke (p : Plan) (e : a.pair ≠ b.pair) : Lift d ℂ :=
  drift e * solo e p.kick

theorem stroke_comm (p : Plan) (e : a.pair ≠ b.pair) (fl : Flavor) (t : ℂ) :
    Commute (p.stroke e) ((fl.shape b).lift t) :=
  (solo_comm ..).mul_left (solo_comm ..)

namespace Valid
variable (h : p.Valid n B) (e : a.pair ≠ b.pair) (bit : Bool) {i : ℕ}
include h

theorem face_kick (z : Phase d) :
    face bit (p.Momentum a ((solo e p.kick).f z)) =
      face bit (p.Momentum a z) + clip p.s p.W (face bit (p.Position a z)) / 2 := by
  rw [h.kick_momentum, face_add, face_clip]

theorem stroke_air (hi : i ≤ p.T) {z : Phase d} (hz : p.Air a b bit i z) :
    p.Air a b bit (i + 1) ((p.stroke e).f z) := by
  rw [stroke, Lift.f_mul, Equiv.Perm.mul_apply]
  constructor
  · exact solo_work _ _ _ (solo_work _ _ _ hz.work)
  · apply hz.flying.step h.runway hi
    · rw [drift_momentum]
      exact h.face_kick e bit z
    · rw [drift_position, face_add, drift_momentum, Position, solo_driver]; rfl

theorem stroke_trace (hi : i ≤ p.T) :
    Trace n B {z | p.Air a b bit i z} (p.strokeWord a b) (p.stroke e) := by
  rw [strokeWord, stroke]
  apply ((h.kick_trace e).subset (fun _ => Air.box h hi)).append
  rw [drift, ← cx_one]
  refine trace_quad _ _ (by rw [cx_one, norm_one]; exact h.one.trans h.bound) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hm := (h.stroke_air e bit hi hz).flying.momentum
  rw [norm_face, stroke, Lift.f_mul, Equiv.Perm.mul_apply, drift_momentum, h.norm_momentum,
    Nat.cast_succ] at hm
  have hw : (i : ℝ) + 1 + 1 ≤ p.W := by
    est [Nat.cast_le (α := ℝ) |>.mpr hi, h.runway.width]
  est [hm, hw, h.total, h.bound, h.r_pos]

end Valid

/-! ### Launch -/

/-- Translate the tested value so the threshold is at zero. -/
def offset (a : Axis d) (θ : RawQ) : RawQ :=
  if (mate a).isLeft then θ else -θ

theorem offset_bound (a : Axis d) (θ : RawQ) :
    ‖cx (offset a θ)‖ = ‖cx θ‖ := by
  rw [offset]
  split
  · rfl
  · rw [cx_neg, norm_neg]

theorem offset_cx (a : Axis d) (θ : RawQ) :
    cx (offset a θ) * (mate a).sign = -cx θ := by
  unfold offset
  cases mate a <;> simp [Axis.sign]

def tilt (a : Axis d) (θ : RawQ) : Germ :=
  sc (cx (offset a θ)) idG + sc (cx (-1)) halfSq

def tiltWord (a : Axis d) (θ : RawQ) : Word d :=
  [(.lin (mate a), offset a θ)] ++ [(.quad (mate a), -1)]

def rise (e : a.pair ≠ b.pair) (θ : RawQ) : Lift d ℂ :=
  solo (across e) (tilt a θ)

theorem rise_position (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) (z : Phase d) :
    p.Position a ((rise e θ).f z) = (z a - cx θ) / p.R - p.Momentum a z := by
  rw [Position, normed, rise, drift_pos e, Momentum]
  simp only [tilt, sc, Pi.add_apply, idG, halfSq, Prod.snd_add, mul_one, cx_neg, cx_one]
  rw [add_mul, offset_cx]
  ring

theorem rise_momentum (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) (z : Phase d) :
    p.Momentum a ((rise e θ).f z) = p.Momentum a z := by
  rw [Momentum, rise, solo_driver]; rfl

/-- The input assumptions for the stretch. -/
structure Base (p : Plan) (a b : Axis d) (θ : RawQ) (bit : Bool) (z : Phase d) : Prop where
  window : Window a z p.allowance (tiny p.T)
  side : Side ((z a).re - θ.toRat) p.separation bit
  work : p.Work b z

namespace Valid

theorem allowed (h : p.Valid n B) : p.allowance ≤ p.A := by
  unfold allowance
  est [h.big, h.a_large]

theorem one_allowed (h : p.Valid n B) : 1 ≤ p.allowance := by
  unfold allowance
  est [h.big]

variable (h : p.Valid n B) (e : a.pair ≠ b.pair) (bit : Bool) {θ : RawQ}
variable (ht : ‖cx θ‖ ≤ p.allowance)
include h ht

theorem rise_trace :
    Trace n B {z | p.Base a b θ bit z} (tiltWord a θ) (rise e θ) := by
  have hcap := h.allowed.trans h.bound
  have hd {z} (hz : p.Base a b θ bit z) : ‖z (mate a)‖ ≤ B :=
    hz.window.second.trans hcap
  rw [tiltWord, rise, tilt, solo_add]
  apply Trace.append
  · exact trace_lin _ _ (by rw [offset_bound]; exact ht.trans hcap) fun _ => hd
  · refine trace_quad _ _ (by simpa using h.one.trans h.bound) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [solo_driver]
    exact hd hz

theorem rise_air {z : Phase d} (hz : p.Base a b θ bit z) :
    p.Air a b bit 0 ((rise e θ).f z) := by
  refine ⟨solo_work _ _ _ hz.work, ?_⟩
  rw [rise_position, rise_momentum]
  obtain ⟨⟨hx, hp, hxi, hpi⟩, hg, _⟩ := hz
  rw [allowance] at hx hp ht
  change ‖z (mate a)‖ ≤ _ at hp
  change |(z (mate a)).im| ≤ _ at hpi
  have hm : ‖p.Momentum a z‖ ≤ 0.001 := by rw [h.norm_momentum]; est [hp, h.r_pos]
  apply launch
  · rw [norm_face]
    apply (norm_sub_le ..).trans
    rw [norm_div, h.norm_r]
    est [hm, hx, ht, h.r_pos]
  · rw [norm_face]; est [hm]
  · simp only [Thin, im_face, sub_im, div_ofReal_im, cx, ratCast_im, sub_zero]
    have hi := h.im_momentum a z
    constructor
    · apply (abs_sub ..).trans
      rw [abs_div, abs_of_pos h.r_pos, hi]
      est [hxi, hpi, h.big]
    · rw [hi]
      est [hpi, h.big]
  · rw [← add_re, ← face_add, sub_add_cancel]
    cases bit
    · change _ ≤ -_ at hg
      change _ ≤ (-_ : ℂ).re
      rw [neg_re, div_ofReal_re, sub_re, cx, ratCast_re]
      rw [separation] at hg
      est [hg, h.r_pos]
    · change p.separation ≤ _ at hg
      rw [separation] at hg
      simp only [face, ↓reduceIte, div_ofReal_re, sub_re, cx, ratCast_re]
      exact (le_div_iff₀ h.r_pos).mpr hg

end Valid

/-! ### Flight -/

def flight (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) (i : ℕ) : Lift d ℂ :=
  (p.stroke e) ^ i * rise e θ

def flightWord (p : Plan) (a b : Axis d) (θ : RawQ) (i : ℕ) : Word d :=
  tiltWord a θ ++ (List.replicate i (p.strokeWord a b)).flatten

theorem flight_comm (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) (i : ℕ)
    (fl : Flavor) (t : ℂ) :
    Commute (p.flight e θ i) ((fl.shape b).lift t) :=
  ((p.stroke_comm e fl t).pow_left _).mul_left (solo_comm ..)

theorem flight_zero (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) :
    p.flight e θ 0 = rise e θ := by
  rw [flight, pow_zero, one_mul]

theorem flight_succ (p : Plan) (e : a.pair ≠ b.pair) (θ : RawQ) (i : ℕ) :
    p.flight e θ (i + 1) = p.stroke e * p.flight e θ i := by
  rw [flight, pow_succ', mul_assoc]; rfl

namespace Valid
variable (h : p.Valid n B) (e : a.pair ≠ b.pair) (bit : Bool)
variable {θ : RawQ} (ht : ‖cx θ‖ ≤ p.allowance)
include h ht

theorem flight_air {i : ℕ} (hi : i ≤ p.T) {z : Phase d} (hz : p.Base a b θ bit z) :
    p.Air a b bit i ((p.flight e θ i).f z) := by
  induction i with
  | zero =>
    rw [flight_zero]
    exact h.rise_air e bit ht hz
  | succ i ih =>
    rw [flight_succ, Lift.f_mul, Equiv.Perm.mul_apply]
    exact h.stroke_air e bit (Nat.le_of_succ_le hi) (ih (Nat.le_of_succ_le hi))

theorem flight_trace {i : ℕ} (hi : i ≤ p.T) :
    Trace n B {z | p.Base a b θ bit z} (p.flightWord a b θ i) (p.flight e θ i) := by
  induction i with
  | zero =>
    rw [flightWord, List.replicate_zero, List.flatten_nil, List.append_nil, flight_zero]
    exact h.rise_trace e bit ht
  | succ i ih =>
    rw [flightWord, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      ← List.append_assoc, flight_succ]
    have hi' := Nat.le_of_succ_le hi
    exact (ih hi').trans (h.stroke_trace e bit hi') (fun _ => h.flight_air e bit ht hi')

end Valid
end Plan
end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

/-!
## Threshold test: action, correction and uncomputation

At full stretch the majority selector works with super-accuracy.
We synthesize the corresponding flavor lift, then insert a ghost
correction to the desired branch lift. This includes the action
variable. Since the branch lift commutes with the entire stretching
map we can then undo that map.

This file gives the complete tester, including NC, with parameters
satisfying finite inequalities as above.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC

variable {d : ℕ}

namespace Plan

open Complex

variable {a b : Axis d}

/-! ### Kernel error bounds -/

theorem iso_error (e : a.pair ≠ b.pair) (F G : Kernel) (z : Phase d)
    {A δ : ℝ} (hA : 1 ≤ A) (hu : ‖z a‖ ≤ A) (hx : ‖z b‖ ≤ A)
    (hv : ‖(F (z a) (z b)).1 - (G (z a) (z b)).1‖ ≤ δ)
    (hf : ‖(F (z a) (z b)).2.1 - (G (z a) (z b)).2.1‖ ≤ δ)
    (hg : ‖(F (z a) (z b)).2.2 - (G (z a) (z b)).2.2‖ ≤ δ) :
    ‖(iso e F).f z - (iso e G).f z‖ ≤ 2 * A * δ ∧
    ‖(iso e F).k z - (iso e G).k z‖ ≤ 2 * A * δ := by
  constructor
  · rw [iso_f, iso_f, flow, flow, add_sub_add_left_eq_sub, grad, grad, add_sub_add_comm,
      ← sub_smul, ← sub_smul]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Axis.norm_vec, Axis.norm_vec]
    est [hf, hg, hA]
  · rw [iso_k, iso_k, centerK, centerK, sub_sub_sub_comm, ← sub_div, add_sub_add_comm,
      ← mul_sub, ← mul_sub]
    apply (norm_sub_le ..).trans
    rw [norm_div, norm_ofNat]
    apply (add_le_add hv (div_le_div_of_nonneg_right (norm_add_le ..) (by est))).trans
    rw [norm_mul, norm_mul]
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul hu hf (norm_nonneg _) (by est [hA]))
        (mul_le_mul hx hg (norm_nonneg _) (by est [hA]))) (by est))) ?_
    est [hv, hA]

theorem flavor_error (fl : Flavor) (e : a.pair ≠ b.pair) (f g : Germ) (z : Phase d)
    {A δ : ℝ} (hA : 1 ≤ A) (hu : ‖z a‖ ≤ A) (hx : ‖z b‖ ≤ A)
    (hv : ‖(f (z a)).1 - (g (z a)).1‖ ≤ δ)
    (hf : ‖(f (z a)).2 - (g (z a)).2‖ ≤ δ) :
    let F := iso e (flavored fl f)
    let G := iso e (flavored fl g)
    ‖F.f z - G.f z‖ ≤ 2 * A * (δ * A ^ (2 : ℕ)) ∧ ‖F.k z - G.k z‖ ≤ 2 * A * (δ * A ^ (2 : ℕ)) := by
  have hd := (norm_nonneg _).trans hv
  have hd' : δ ≤ δ * A ^ (2 : ℕ) := by est [hd, hA]
  have prod {v w x : ℂ} (h : ‖v - w‖ ≤ δ) (hx : ‖x‖ ≤ A ^ (2 : ℕ)) :
      ‖v * x - w * x‖ ≤ δ * A ^ (2 : ℕ) := by
    rw [← sub_mul, norm_mul]; exact mul_le_mul h hx (norm_nonneg _) hd
  have hx' : ‖z b‖ ≤ A ^ (2 : ℕ) := by est [hx, hA]
  have hxx : ‖z b ^ (2 : ℕ) / 2‖ ≤ A ^ (2 : ℕ) := by
    rw [norm_div, norm_pow, norm_ofNat]; est [hx, hA]
  cases fl
  · exact iso_error e _ _ z hA hu hx (hv.trans hd') (hf.trans hd')
      (by simpa [flavored, single] using hd.trans hd')
  · exact iso_error e _ _ z hA hu hx (prod hv hx') (prod hf hx') (hv.trans hd')
  · exact iso_error e _ _ z hA hu hx (prod hv hxx) (prod hf hxx) (prod hv hx')

/-! ### Approximation at full stretch -/

def coeff (bit : Bool) (t : RawQ) : RawQ := if bit then t else 0

def gate (b : Axis d) (fl : Flavor) (t : RawQ) : Lift d ℂ :=
  (fl.shape b).lift (cx t)

theorem gate_good (b : Axis d) (fl : Flavor) (t : RawQ) : (gate b fl t).Good := by
  rw [gate, cx, ← ofReal_ratCast]
  exact .shape _ _

theorem coeff_bound (bit : Bool) (t : RawQ) :
    ‖cx (coeff bit t)‖ ≤ ‖cx t‖ := by
  rw [coeff]; split
  · exact le_rfl
  · rw [cx_zero, norm_zero]; exact norm_nonneg _

variable {p : Plan} {n : ℕ} {B : ℝ}

namespace Valid
variable (h : p.Valid n B)
include h

theorem selector_accuracy (bit : Bool) {u : ℂ} (fits : u ∈ p.arena)
    (finish : 0.75 ≤ (face bit (p.normed u)).re) :
    ‖(if bit then 1 else 0) - (selector p.center p.m u).1‖ ≤ err p.s ∧
    ‖(selector p.center p.m u).2‖ ≤ 3 * err p.s := by
  let x := p.normed u / p.W
  have ha : Admits p.s x := Fits.center fits
  have hs : ‖sel p.s x - (if bit then 1 else 0)‖ ≤ err p.s ∧
      ‖elastic (turns p.s) x‖ ≤ 5 * err p.s := by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      apply ha.low
      change 0.75 ≤ (-p.normed u).re at finish
      rw [neg_re] at finish
      unfold x
      rw [div_ofReal_re]
      est [finish, h.runway.sep, h.w_large]
    · apply ha.high
      change 0.75 ≤ (p.normed u).re at finish
      unfold x
      rw [div_ofReal_re]
      est [finish, h.runway.sep, h.w_large]
  rw [m, selector_apply p.center u x (p.center_arg u), norm_sub_rev]
  refine ⟨hs.1, ?_⟩
  have hu : 1 ≤ ‖u‖ := by
    have hv := finish.trans (re_le_norm _)
    rw [norm_face, normed, norm_div, h.norm_r] at hv
    est [hv, h.big]
  change ‖sens _ x * cx _ / 2‖ ≤ _
  apply le_trans (le_mul_of_one_le_right (norm_nonneg _) hu)
  have he := p.center_arg u
  rw [show cx p.center.2 = 0 from cx_zero, add_zero] at he
  rw [norm_div, norm_ofNat, div_mul_eq_mul_div, ← norm_mul, mul_assoc, he, mul_comm,
    ← elastic]
  change ‖elastic _ x‖ / 2 ≤ _
  est [hs.2]

theorem middle_trace (e : a.pair ≠ b.pair) (bit : Bool) (fl : Flavor) (t : RawQ)
    (ht : ‖cx t‖ ≤ 2 * fl.limit p.A) :
    Trace n B {z | p.Air a b bit p.T z}
      (signalWord a b fl p.center p.m p.scale t ++ [idle]) (gate b fl (coeff bit t)) := by
  have he := signal_trace (p := frame h a) h.center_safe h.room e fl t ht
  refine (he.subset (fun _ => Air.box h le_rfl)).correct (gate_good ..)
    (show 0 ≤ B by est [h.one, h.bound]) ?_
  intro z hz
  change p.Air a b bit p.T z at hz
  have hu := (hz.box h le_rfl).1
  have hA := le_trans zero_le_one h.one
  have hd : 2 * p.A * ((2 * p.A * (3 * err p.s)) * p.A ^ (2 : ℕ)) ≤ eps n := by
    apply le_trans _ h.error
    rw [pow_succ _ 4]
    have hp : 0 ≤ err p.s * p.A ^ (4 : ℕ) := mul_nonneg (err_pos _).le (pow_nonneg hA _)
    est [h.one, hp]
  have ht' : ‖cx t‖ ≤ 2 * p.A := ht.trans (by
    rw [Flavor.limit]
    split
    · est [h.one]
    · exact le_rfl)
  rw [gate, ← flavored_cn e, signal]
  have hs := h.selector_accuracy bit hu hz.flying.finish
  apply And.imp (fun hx => le_trans hx hd) (fun hx => le_trans hx hd)
  refine flavor_error fl e _ _ z h.one (h.arena_bound hu) (hz.work _ rfl) ?_ ?_
  · have hc : cx (coeff bit t) = cx t * (if bit then 1 else 0) := by
      rw [coeff]
      split
      · rw [mul_one]
      · rw [mul_zero, cx_zero]
    simp only [cn, sc, hc]
    rw [← mul_sub, norm_mul]
    exact mul_le_mul ht' (hs.1.trans (by est [err_pos p.s])) (norm_nonneg _) (by est [hA])
  · simp only [cn, sc, zero_sub, norm_neg, norm_mul]
    exact mul_le_mul ht' hs.2 (norm_nonneg _) (by est [hA])

end Valid

/-! ### The two-way test -/

def test (p : Plan) (a b : Axis d) (fl : Flavor) (θ lo hi : RawQ) : Word d :=
  let w := p.flightWord a b θ p.T
  let y := signalWord a b fl p.center p.m p.scale (hi - lo)
  w ++ (y ++ [idle]) ++ undo w ++ [(fl.shape b, lo)]

theorem test_length (p : Plan) (a b : Axis d) (θ lo hi : RawQ) :
    (p.test a b .quad θ lo hi).length = (p.test a b .quad θ 0 0).length := by
  simp only [test, List.length_append]
  rw [signal_length_quad a b p.center p.m p.scale (hi - lo) (0 - 0)]
  rfl

theorem gate_fixed (e : a.pair ≠ b.pair) (fl : Flavor) (t : RawQ) (z : Phase d) :
    (gate b fl t).f z a = z a := by
  rw [gate, ← flavored_cn e, iso_first]

theorem gate_driver (e : a.pair ≠ b.pair) (fl : Flavor) (t : RawQ) (z : Phase d) :
    (gate b fl t).f z b = z b := by
  rw [gate, ← flavored_cn e, iso_second]

theorem work_of_pair {z : Phase d} (hb : ‖z b‖ ≤ p.A) (hm : ‖z (mate b)‖ ≤ p.A) : p.Work b z :=
  (box_iff.mpr (show z b ∈ Set.univ ∧ _ from ⟨trivial, hb, hm⟩)).2

namespace Valid
variable (h : p.Valid n B)
include h

theorem gate_base (e : a.pair ≠ b.pair) (fl : Flavor) (t : RawQ)
    (ht : ‖cx t‖ ≤ 2 * fl.limit p.allowance)
    {z : Phase d} {θ : RawQ} {bit : Bool}
    (hz : p.Base a b θ bit z)
    (hb : ‖z b‖ ≤ p.allowance) (hm : ‖z (mate b)‖ ≤ p.allowance) :
    p.Base a b θ bit ((gate b fl t).f z) := by
  have hm' : (gate b fl t).f z a.swap = z a.swap := gate_fixed (across e) ..
  constructor
  · exact ⟨by rw [gate_fixed e]; exact hz.window.first,
      by rw [hm']; exact hz.window.second,
      by rw [gate_fixed e]; exact hz.window.im_first,
      by rw [hm']; exact hz.window.im_second⟩
  · rw [gate_fixed e]; exact hz.side
  · refine work_of_pair (by rw [gate_driver e]; exact hb.trans h.allowed) ?_
    rw [gate, ← flavored_cn e, iso_mate]
    have hcap : 3 * p.allowance ≤ p.A := by unfold allowance; est [h.a_large, h.big]
    apply (norm_add_le ..).trans
    rw [norm_mul, Axis.norm_sign, mul_one]
    cases fl
    · simp only [flavored, single, norm_zero]
      est [hm, hcap]
    · change _ + ‖cx t‖ ≤ _
      change _ ≤ 2 * p.allowance at ht
      est [ht, hm, hcap]
    · change _ + ‖cx t * z b‖ ≤ _
      change _ ≤ 2 * 1 at ht
      rw [norm_mul]
      est [ht, hb, hm, hcap]

end Valid

theorem gate_add (b : Axis d) (fl : Flavor) (lo hi : RawQ) (bit : Bool) :
    gate b fl (if bit then hi else lo) =
      gate b fl lo * gate b fl (coeff bit (hi - lo)) := by
  rw [gate, gate, gate, ← Shape.lift_add, coeff]
  split
  · rw [cx_sub, add_sub_cancel]
  · rw [cx_zero, add_zero]

theorem driver_mem {i : Axis d} {fl : Flavor} (h : i ∈ (fl.shape b).drivers) : i = b := by
  cases fl
  · exact False.elim (Finset.notMem_empty _ h)
  · exact Finset.mem_singleton.mp h
  · exact Finset.mem_singleton.mp h

theorem limit_mono (fl : Flavor) {x y : ℝ} (h : x ≤ y) : fl.limit x ≤ fl.limit y := by
  unfold Flavor.limit; split
  · exact le_rfl
  · exact h

theorem sound (h : p.Valid n B) (e : a.pair ≠ b.pair)
    (fl : Flavor) (bit : Bool) {θ lo hi : RawQ}
    (ht : ‖cx θ‖ ≤ p.allowance)
    (hl : ‖cx lo‖ ≤ fl.limit p.allowance)
    (hh : ‖cx hi‖ ≤ fl.limit p.allowance)
    (D : Set (Phase d))
    (hw : ∀ z ∈ D,
      Window a z p.allowance (tiny p.T) ∧
      Window b z p.allowance (tiny p.T) ∧
      Side ((z a).re - θ.toRat) p.separation bit) :
    Trace n B D (p.test a b fl θ lo hi) (gate b fl (if bit then hi else lo)) := by
  have base : ∀ z ∈ D, p.Base a b θ bit z := by
    intro z hz
    obtain ⟨ha, hb, hs⟩ := hw z hz
    exact ⟨ha, hs, work_of_pair (hb.first.trans h.allowed) (hb.second.trans h.allowed)⟩
  have hd : ‖cx (hi - lo)‖ ≤ 2 * fl.limit p.allowance := by
    rw [cx_sub]
    est [hl, hh]
  have ht₁ := h.flight_trace e bit ht le_rfl
  have ht₂ := h.middle_trace e bit fl (hi - lo) (hd.trans (by est [limit_mono fl h.allowed]))
  rw [test, gate_add]
  apply Trace.append
  · refine (ht₁.subset (fun z => base z)).around (ht₂.subset ?_) (ht₁.subset ?_)
      (p.flight_comm e θ p.T fl _)
    · rintro _ ⟨z, hz, rfl⟩
      exact h.flight_air e bit ht le_rfl (base z hz)
    · rintro _ ⟨z, hz, rfl⟩
      have hb := (hw z hz).2.1
      exact h.gate_base e fl _ ((coeff_bound ..).trans hd) (base z hz) hb.first hb.second
  · have hcap := h.allowed.trans h.bound
    apply Trace.step
    · rw [← norm_cx]
      exact hl.trans (by unfold Flavor.limit; split; exact h.one_allowed.trans hcap; exact hcap)
    · rintro _ ⟨z, hz, rfl⟩ i hi'
      rw [driver_mem hi', gate_driver e]
      exact (hw z hz).2.1.first.trans hcap

end Plan

theorem runs_test {α : Type*} {C : Ctx α} {p : α → Plan} {a b : α → Axis d} {fl θ lo hi}
    (hT : Runs .nc C (fun x => (p x).T))
    (pT : C.Poly (fun x => (p x).T))
    (hm : Runs .nc C (fun x => (p x).m))
    (pm : C.Poly (fun x => 2 ^ (p x).m))
    (hr : Runs .nc C (fun x => (p x).r))
    (hw : Runs .nc C (fun x => (p x).w))
    (hs : Runs .nc C (fun x => (p x).scale))
    (ha : Runs .nc C a) (hb : Runs .nc C b)
    (hf : Runs .nc C fl) (ht : Runs .nc C θ) (hl : Runs .nc C lo) (hh : Runs .nc C hi) :
    Runs .nc C (fun x => (p x).test (a x) (b x) (fl x) (θ x) (lo x) (hi x)) := by
  have : Runs .nc C (fun x => (fl x).shape (b x)) :=
    (hf.pair hb).finite (fun x => x.1.shape x.2)
  unfold Plan.test Plan.flightWord Plan.tiltWord Plan.offset Plan.strokeWord Plan.kickWord
    Plan.lower Plan.upper Plan.center Plan.weight
  nc

/-! ### Parameter choice

T linear, W quadratic, s logarithmic. The selectors have polynomial
amplification (`gain`) and super-small `err`. R and A are
quasipolynomial; the final exponent also covers the smallness
needed on imaginary parts.
-/

open Filter

def turnsT (k n : ℕ) : ℕ := (k + 2) * n
def spanW (k n : ℕ) : ℕ := (turnsT k n + 1) ^ 2 + 1
def precision (k n : ℕ) : ℕ := 100 * spanW k n + (n ^ 2 + turnsT k n * 7)
def budget (k : ℕ) : ℕ := (k + 2) * 5

def plan (k n : ℕ) : Plan where
  T := turnsT k n
  s := (precision k n).size
  r := qp (k + 2) n
  w := spanW k n
  scale := qp (k + 3) n

theorem plan_r (k n : ℕ) : (plan k n).R = qp (k + 2) n := by simp [Plan.R, plan]
theorem plan_w (k n : ℕ) : (plan k n).W = spanW k n := by simp [Plan.W, plan]
theorem plan_a (k n : ℕ) : (plan k n).A = qp (k + 3) n := by simp [Plan.A, plan]

section
variable {α : Type*} {l : Filter α} {base n : α → ℕ}

theorem poly_span (k : ℕ) (hn : NC.IsPoly l base n) :
    NC.IsPoly l base (fun x => spanW k (n x)) := by
  unfold spanW turnsT
  nc

theorem poly_turns (k c : ℕ) (hn : NC.IsPoly l base n) :
    NC.IsPoly l base (fun x => c ^ (plan k (n x)).m) := by
  have hp : NC.IsPoly l base (fun x => precision k (n x)) := by
    unfold precision turnsT
    nc [poly_span k hn]
  simp only [Plan.m, plan, turns, pow_add, pow_mul]
  exact ((hp.pow_size _).mul (hp.pow_size _)).mul (.const _)

end

theorem runs_plan {α : Type} {C : Ctx α} {n : α → ℕ} {a b : α → Axis d} {fl θ lo hi}
    (k : ℕ) (hn : Runs .nc C n) (pn : C.Poly n)
    (ha : Runs .nc C a) (hb : Runs .nc C b)
    (hf : Runs .nc C fl) (ht : Runs .nc C θ) (hl : Runs .nc C lo) (hh : Runs .nc C hi) :
    Runs .nc C (fun x => (plan k (n x)).test (a x) (b x) (fl x) (θ x) (lo x) (hi x)) := by
  refine runs_test ?_ ?_ ?_ (poly_turns k 2 pn) ?_ ?_ ?_ ha hb hf ht hl hh
  all_goals simp only [Plan.m, turns, plan, precision, spanW, turnsT]; nc

def tester (d k : ℕ) : Threshold d where
  K := budget k
  test n := (plan k n).test

theorem runway_small {T s : ℕ} {W : ℝ}
    (hb : 1000 ≤ (2 : ℝ) ^ T) (hw : (T + 1 : ℝ) ^ (2 : ℕ) + 1 ≤ W)
    (hsep : 100 * W ≤ 2 ^ s) (hw' : W ≤ 2 ^ T) (hg : gain s ≤ 2 ^ T) (he : T * 7 ≤ 2 ^ s) :
    Runway T s W := by
  have hb' : 1 ≤ (2 : ℝ) ^ T := by est [hb]
  have hp : 0 < ((2 : ℝ) ^ T) ^ (5 : ℕ) := pow_pos (by est [hb']) _
  refine ⟨hw, hsep, (tiny_le T).trans (by est [hb]), ?_, ?_⟩
  · rw [err, one_div_pow, tiny, mul_one_div]
    apply (div_le_div_iff₀ (pow_pos (by est) _) hp).mpr
    rw [one_mul]
    apply le_trans _ (pow_le_pow_right₀ (by est) he)
    rw [pow_mul, show (7 : ℕ) = 2 + 5 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by est [hw', hb]) hp.le
  · have hf : (4 : ℝ) ^ T = (2 ^ T : ℝ) ^ (2 : ℕ) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [tiny, hf, ← mul_assoc, ← mul_assoc, mul_one_div]
    apply (div_le_iff₀ hp).mpr
    est [hb, hg, one_le_gain s]

theorem error_small {n T s : ℕ} {A : ℝ}
    (hb : 1000 ≤ (2 : ℝ) ^ T) (ha : 0 ≤ A) (ha' : A ≤ 2 ^ T) (he : n ^ 2 + T * 7 ≤ 2 ^ s) :
    100 * err s * A ^ (5 : ℕ) ≤ eps n := by
  rw [mul_right_comm, err, one_div_pow, mul_one_div]
  unfold eps
  apply (div_le_div_iff₀ (pow_pos (by est) _) (pow_pos (by est) _)).mpr
  rw [one_mul]
  apply le_trans _ (pow_le_pow_right₀ (by est) he)
  rw [pow_add, pow_mul, mul_comm (100 * _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by est) _)
  rw [show (7 : ℕ) = 2 + 5 from rfl, pow_add]
  exact mul_le_mul (by est [hb]) (pow_le_pow_left₀ ha ha' _) (pow_nonneg ha _) (sq_nonneg _)

theorem sep_ok {k n : ℕ} (hb : 1000 ≤ (2 : ℝ) ^ n) (hr : (plan k n).R ≤ 2 ^ n) :
    (plan k n).separation ≤ gap k n := by
  rw [Plan.separation, div_mul_eq_mul_div, gap]
  apply (div_le_div_iff₀ (pow_pos (by est) _) (pow_pos (by est) _)).mpr
  rw [one_mul, show (plan k n).T = k * n + n * 2 by
    change (k + 2) * n = _; rw [Nat.add_mul, Nat.mul_comm 2]]
  rw [pow_add, pow_mul _ n 2, mul_comm (3 * _)]
  exact mul_le_mul_of_nonneg_left (by est [hr, hb]) (pow_nonneg (by est) _)

theorem gap_eq (k n : ℕ) : gap (budget k) n = tiny (plan k n).T := by
  rw [gap, budget, Nat.mul_right_comm, pow_mul]
  rfl

theorem valid_of_sizes (k n : ℕ) (hb : 1000 ≤ (2 : ℝ) ^ n)
    (hw : (plan k n).W ≤ (plan k n).R)
    (hg : gain (plan k n).s ≤ (plan k n).R)
    (hd : (ratio : ℝ) ^ ((plan k n).m + 2) ≤ (plan k n).A)
    (hbig : 1000 ≤ (plan k n).R)
    (hr : (plan k n).R ^ (4 : ℕ) ≤ (plan k n).A)
    (ha : (plan k n).A ≤ 2 ^ n)
    (hq : (plan k n).A ^ (2 : ℕ) ≤ qp (budget k) n) :
    (plan k n).Valid n (qp (budget k) n) := by
  let p := plan k n
  have hT : (2 : ℝ) ^ n ≤ 2 ^ p.T := pow_le_pow_right₀ (by est)
    (show n ≤ (k + 2) * n from Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hR : p.R ≤ 2 ^ p.T :=
    (le_self_pow₀ (show 1 ≤ (plan k n).R by est [hbig]) (by decide : 4 ≠ 0)).trans
      (hr.trans (ha.trans hT))
  have wp : (p.T + 1 : ℝ) ^ (2 : ℕ) + 1 ≤ p.W := by
    rw [plan_w, spanW]; push_cast; exact le_rfl
  have tall : 100 * spanW k n + (n ^ 2 + p.T * 7) ≤ 2 ^ p.s := (Nat.lt_size_self (precision k n)).le
  have he : n ^ 2 + p.T * 7 ≤ 2 ^ p.s := (Nat.le_add_left ..).trans tall
  have sep : 100 * p.W ≤ 2 ^ p.s := by
    rw [plan_w]
    exact_mod_cast (Nat.le_add_right ..).trans tall
  refine ⟨hbig, runway_small (hb.trans hT) wp sep (hw.trans hR) (hg.trans hR)
    ((Nat.le_add_left ..).trans he), ?_, ?_, ?_⟩
  · change (p.R * p.W) ^ (2 : ℕ) ≤ p.A
    apply le_trans _ hr
    change _ ≤ p.R ^ (4 : ℕ)
    have hs : p.W ^ (2 : ℕ) ≤ p.R ^ (2 : ℕ) := pow_le_pow_left₀ (by est [wp]) hw _
    rw [mul_pow, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · rw [sq] at hq
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hq
  · exact error_small (hb.trans hT) (norm_nonneg _) (ha.trans hT) he

theorem valid_eventually (k : ℕ) :
    ∀ᶠ n in atTop,
      (plan k n).Valid n (qp (budget k) n) ∧
      qp k n ≤ (plan k n).allowance ∧
      (plan k n).separation ≤ gap k n := by
  have hid : NC.IsPoly atTop (fun n : ℕ => n) (fun n => n) := NC.IsPoly.self
  filter_upwards [eventually_ge_atTop 1000, qp_le_pow_eventually (k + 3),
    qp_dominates (poly_span k hid), qp_dominates (poly_turns k 100 hid),
    qp_dominates ((poly_turns k ratio hid).mul (.const (ratio ^ 2))),
    qp_pow_eventually (k + 1) 2, qp_pow_eventually (k + 2) 4, qp_pow_eventually (k + 3) 2]
    with n hn ha hw hg hd hb hr hq
  have hbig : 1000 ≤ qp (k + 1) n := calc
    _ ≤ n + 2 := Nat.le_add_right_of_le hn
    _ ≤ qp 1 n := qp_ge_self n
    _ ≤ qp (k + 1) n := qp_mono (by omega) n
  have hR : 1000 ≤ qp (k + 2) n := hbig.trans (qp_mono (by omega) n)
  have hRn : qp (k + 2) n ≤ 2 ^ n := (qp_mono (by omega) n).trans ha
  have hbn : 1000 ≤ (2 : ℝ) ^ n := by exact_mod_cast hR.trans hRn
  refine ⟨?_, ?_, sep_ok hbn (by rw [plan_r]; exact_mod_cast hRn)⟩
  · have hm : qp 2 n ≤ qp (k + 2) n := qp_mono (by omega) n
    apply valid_of_sizes k n hbn
    · rw [plan_w, plan_r]; exact Nat.cast_le.mpr (hw.trans hm)
    · rw [plan_r]
      change (100 : ℝ) ^ (plan k n).m ≤ _
      exact_mod_cast hg.trans hm
    · rw [pow_add, plan_a]
      exact_mod_cast hd.trans (qp_mono (by omega : 2 ≤ k + 3) n)
    · rw [plan_r]; exact_mod_cast hR
    · rw [plan_r, plan_a]; exact_mod_cast hr
    · rw [plan_a]; exact_mod_cast ha
    · rw [plan_a]
      exact_mod_cast hq.trans (qp_mono (by unfold budget; omega : k + 3 + 1 ≤ budget k) n)
  · rw [Plan.allowance, plan_r, le_div_iff₀ (by est)]
    rw [sq] at hb
    exact_mod_cast (Nat.mul_le_mul (qp_mono (Nat.le_succ k) n) hbig).trans hb

theorem correct (d k : ℕ) : (tester d k).Correct k where
  eventual := by
    filter_upwards [valid_eventually k] with n hn
    intro a b θ lo hi f e ht hl hh D bit hd
    obtain ⟨v, hq, hs⟩ := hn
    refine Plan.sound v e f bit (θ := θ) (by rw [norm_cx]; exact ht.trans hq)
      (lo := lo) (by rw [norm_cx]; exact hl.trans (Plan.limit_mono f hq))
      (hi := hi) (by rw [norm_cx]; exact hh.trans (Plan.limit_mono f hq)) D ?_
    intro z hz
    obtain ⟨ha, hb, hg⟩ := hd z hz
    rw [show gap (tester d k).K n = _ from gap_eq k n] at ha hb
    refine ⟨⟨ha.first.trans hq, ha.second.trans hq, ha.im_first, ha.im_second⟩,
      ⟨hb.first.trans hq, hb.second.trans hq, hb.im_first, hb.im_second⟩, ?_⟩
    cases bit
    · exact le_trans hg (neg_le_neg hs)
    · exact hs.trans hg
  quad_length n := Plan.test_length (plan k n)
  runs := runs_plan k

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

public theorem thresholdTheorem : ThresholdTheorem :=
  fun d k => ⟨_, Stretch.correct d k⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker
