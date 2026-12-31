module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Gears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Ferry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Slopes on the wall

We need control transverse to an edge of the aperture. The
fundamental differential estimate is for the angle coordinate,
more precisely the probe for the edge (`Contacts`). This will be exactly
the depth we use in contacts.

We give the differential arguments for the tests of sleeve
contacts. For the setup we assume the basic claims about the
spot of each contact (the `Spot` for a due token). There are
two main settings:

* `Meter` hypotheses: a single year equipped for measuring.
  We obtain the dial claims and a key positivity sign for
  wall-wall crossings.
* `Signal` hypotheses: includes the meter, and the setting
  for the tests (querying the sleeves over both days).
  Here we get the signs for crossing, for the
  quantitative corner tests and for tests of radial orientation.

As to actual entries into sleeves, that's elsewhere; our job
will be done when we've furnished the differentials with
the right signs and sizes. The tests on pairs of sleeves
are phrased in `Facet.Zinc`. Thus ultimately we deliver
`Signal.pair`, and so forth.

### Steering for the estimates

* For aperture and time (`a`, `t`), take the meridian tangent `m`
  in the model. To predict the differential along physical `τ`, pair
  `m` with (`dz`, `dR`) for `τ`, by taking a 2-by-2 determinant.
  Use also an edge orientation sign. The actual differential
  times a positive determinant should agree with this estimate to
  high accuracy. The error should be small relative to the length,
  taken here to be the usual size plus the absolute value of `dR`.
* From good estimates like this, one can also use `m` at slightly
  different aperture and time, still with high accuracy.
* Also, for spatially extremely close points, we can estimate at one
  point using the tangent measures (`dz`, `dR`) at the other.

This will let us work with contact directions at one point and go
on using them nearby. We don't need to keep track of the dividing
factor (positive determinant); a clear relation of signs will do.
See `Photo`.

We prove here also estimates for rates, as we later need to consider
vectors from the agency of the wall in putting something into or
out of a sleeve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KSolve KArith

/-! ## Terms -/

@[expose] public section

open Ultra ZoomCalc
open Set

open Zinc hiding depth
open Roads Silo
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Zoom]

/-- Slope of a probe. -/
def flux (g : Pin → K) (x : Pin) (τ : K4) : K :=
  difZ g x (0, τ)

/-- A probe as needed for measurements. -/
structure Meter (f : Aiming) (b : Brochure) : Prop where
  kit : Kit b
  angle {w e z x} : sight z → Place b w e z x → f b w x = z.1 1
  hol (w l x) : HolAt (probe f b w l) x
  read {w e z x} : sight z → Place b w e z x →
    ∀ l u, flux (probe f b w l) x (vec b w e x.1 z u) = sigil l * u.1 1

/-- A position near the edge. -/
structure Latch (b : Brochure) (w : Copy) (x : Pin) (l e : Bool) (z : Param K) : Prop where
  in_sight : sight z
  place : Place b w e z x
  close : |lip w l (z.1 1)| ≤ p^600

/-- Near on the meridian. -/
structure Near (h : Hall K) (z t : Param K) : Prop where
  angle : |z.1 1 - t.1 1| ≤ h.d ^ s 247
  time : |z.2 - t.2| ≤ h.d ^ s 247

variable [Peaks] [PiecerAll] [Iron]

/-- Layers against which we work. -/
structure Backdrop (c : Coupon) : Prop where
  rim : Local c .rim
  fly : Local c .fly
  arc : Local c .arc
  bridge : Funded c .bridge
  mate : Funded c .mate
  music : Music c
  cast : Factory.studio.cast

/-- What's assumed for slope tests on single sleeves and pairs. -/
structure Signal (f : Aiming) (c : Coupon) : Prop extends Backdrop c where
  meter (d) : Meter f (c.day d)
  packed (d) : Packed (c.day d)
  hall (d) : (c.day d).hall = c.y.hall
  widths (d) : width (c.day d) ∈ Ioc 0 (gamma c.y.hall / 1000)
  slide {q w d x e z y} (d') :
    x ∈ nudge c.y.hall q → sight z → Place (c.day d) w e z x →
    y ∈ nudge c.y.hall q →
    ∃ t ∈ Course.sheet p, Place (c.day d') w e t y ∧ Near c.y.hall z t
  picks : Picks f c
  spot {w q} : Due c q (Copy.token w) → Spot f c w q

end

section
open Ultra ZoomCalc
open Set

namespace Compass

/-! ## Elementary trigonometric bounds for the slopes -/

section
open scoped TrigBox

open Bridge Real

theorem change_bound {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (bound : ∀ z ∈ Icc (-1.5) 1.5, |g z| ≤ 4)
    {t u : ℝ} (ht : |t| < 1.5) (hu : |u| < 1.5) :
    |f t - f u| ≤ 4 * |t-u| := by
  wlog h : u ≤ t generalizing u t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this hu ht (le_of_not_ge h)
  obtain ⟨z, hz, e⟩ := secant h fun x _ => d x
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (bound z (Icc_subset_Icc (abs_le.mp hu.le).1 (abs_le.mp ht.le).2 hz))
    (abs_nonneg _)

theorem sin_bound (t : ℝ) (ht : |t| < 1.5) :
    0.5*t^2 ≤ sin t * t := by
  wlog h : 0 ≤ t generalizing t
  · simpa using this (-t) (by simpa using ht) (neg_nonneg.mpr (le_of_not_ge h))
  have a := mul_le_sin h (by karith [(abs_lt.mp ht).2, pi_gt_three])
  have b : 0.5 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by karith [pi_lt_four])
  karith [a*h, b * sq_nonneg t]

open scoped ZoomCalc.Ferry
variable [Zoom]

theorem wave {t : K} (ht : |t| < 1.5) :
    0.5*t^2 ≤ t.sin * t ∧ 1-t^2/2 ≤ t.cos ∧
      |sinhK t| ≤ 4 ∧ |coshK t| ≤ 4 := by
  have room : |t| ≤ 100 := ht.le.trans (by norm_num)
  revert ht
  ferry [t] via [sinh_reads, cosh_reads]
  · intro t ht
    have k : t ∈ Icc (-1.5) 1.5 := abs_le.mp ht.le
    exact ⟨sin_bound t ht, one_sub_sq_div_two_le_cos,
      by trigbox [k], by trigbox [k]⟩
  all_goals first | exact room | exact two_ne_zero

theorem tide {t u : K} (ht : |t| < 1.5) (hu : |u| < 1.5) :
    |sinhK t-sinhK u| ≤ 4*|t-u| ∧ |coshK t-coshK u| ≤ 4*|t-u| := by
  have a := ht.le.trans (by norm_num : (1.5:K) ≤ 100)
  have b := hu.le.trans (by norm_num : (1.5:K) ≤ 100)
  revert ht hu
  ferry [t, u] via [sinh_reads, cosh_reads]
  · intro t u ht hu
    exact ⟨change_bound hasDerivAt_sinh (by intro z hz; trigbox [hz]) ht hu,
      change_bound hasDerivAt_cosh (by intro z hz; trigbox [hz]) ht hu⟩
  all_goals assumption

end

open Zinc Roads
open Hall (radius)
open Room.Zones (ray)
open ZoomCalc.Cart ZoomCalc.BigZ

open scoped Light

variable [Zoom]

/-! ## Meridional rate and estimates -/

structure Steer where
  r : K
  /-- Negative of rate of vertical cosine. -/
  b : K

def Steer.Firm (m : Steer) : Prop := |m.r| ≤ 10 ∧ |m.b| ≤ 1
def Steer.Within (m n : Steer) (δ : K) : Prop :=
  |m.r - n.r| ≤ δ ∧ |m.b - n.b| ≤ δ

section

open Bridge (sinhK coshK)
variable [Grain]

/-- Model rates along the curve. -/
def steer (w : Copy) (a t : K) : Steer where
  r := radialDot p w a t
  b := a.cos * t.sin

abbrev course (w : Copy) (z : Param K) := steer w (z.1 1) z.2

theorem r_eq (w : Copy) (a t : K) :
    (steer w a t).r = (tip p w - center w a) * sinhK t + vel p a * coshK t := rfl

theorem b_eq (w : Copy) (a t : K) : (steer w a t).b = a.cos * t.sin := rfl

theorem vel_eq (a : K) : vel p a = 0.0001 - a / p.sqrt := rfl

variable [Starlight]

theorem tip_center (w a) : |tip p w - center w a| ≤ 1.5 := by
  unfold tip
  change |0.116 - _ - w.sign * a.sin| ≤ _
  split <;> wks [copy_abs w]

variable {z y : Param K}

theorem level (hz : z ∈ band p) :
    |vel p (z.1 1)| ≤ 0.01 := by
  rw [vel_eq]
  wks [hz.1]

omit [Starlight] in
theorem arc (hz : z ∈ band p) : |z.2| < 1.5 :=
  hz.2.trans_lt (by norm_num)

theorem firm (w) (hz : z ∈ band p) : (course w z).Firm := by
  constructor
  · rw [r_eq]
    ksolve [tip_center w (z.1 1), level hz, (wave (arc hz)).2.2]
  · rw [b_eq]
    ksolve []

theorem faces (w) (hz : z ∈ band p) :
    0.4*z.2^2 ≤ (course w z).b * z.2 := by
  rw [b_eq, mul_assoc]
  have h := wave (t := z.1 1) (by wks [hz.1])
  have s := (wave (arc hz)).1
  have c : 0.9 ≤ (z.1 1).cos := by wks [hz.1, h.2.1]
  karith [c*s, s, c*sq_nonneg z.2, sq_nonneg z.2]

omit [Starlight] in
theorem tip_center_diff (w a c) :
    |(tip p w - center w a) - (tip p w - center w c)| ≤ |a-c| := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm, center, center, ← mul_sub,
    abs_mul, copy_abs, one_mul]
  exact a.abs_sin_sub_sin_le c

theorem within {z y : Param K} {d : K} (w)
    (hz : z ∈ band p) (hy : y ∈ band p)
    (ha : |z.1 1-y.1 1| ≤ d) (ht : |z.2-y.2| ≤ d) :
    (course w z).Within (course w y) (d/p) := by
  constructor
  · rw [r_eq, r_eq, add_sub_add_comm]
    have hv : |vel p (z.1 1) - vel p (y.1 1)| ≤ d/p.sqrt := by
      rw [vel_eq, vel_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div,
        abs_of_nonneg (K.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right ha (K.sqrt_nonneg _)
    have e := tide (arc hz) (arc hy)
    have m := (wave (arc hy)).2.2
    refine (abs_add_le ..).trans ((add_le_add
      (Staff.product (tip_center _ _) (tip_center_diff ..) e.1 m.1)
      (Staff.product (level hz) hv e.2 m.2)).trans ?_)
    wks [ha, ht]
  · rw [b_eq, b_eq]
    refine (Staff.product (K.abs_cos_le_one _) (K.abs_cos_sub_cos_le ..)
      (K.abs_sin_sub_sin_le ..) (K.abs_sin_le_one _)).trans ?_
    wks [ha, ht]

end

/-! ## Tangent measures -/

/-- Region safe for meridional estimates. -/
def Safe (x : K4) : Prop := 1 ≤ radius x ∧ 0.1 ≤ |x 3|

/-- Tangent length in the scales of interest. -/
def length (h : Hall K) (x τ : K4) : K := size τ + |dR h x τ|

/-- Paired measure on tangents. -/
def aim (h : Hall K) (x : K4) (m : Steer) (l : Bool) (τ : K4) : K :=
  sigil l * (-m.r * dz x τ - m.b * dR h x τ)

theorem aim_abs (h x m l τ) :
    |aim h x m l τ| = |-m.r * dz x τ - m.b * dR h x τ| := by
  rw [aim, abs_mul, sigil_abs, one_mul]

section
variable [GenericTheory]

theorem measures (h x τ) :
    0 ≤ length h x τ ∧ size τ ≤ length h x τ ∧ |dR h x τ| ≤ length h x τ := by
  have t := size_nonneg τ
  unfold length
  exact ⟨add_nonneg t (abs_nonneg _), le_add_of_nonneg_right (abs_nonneg _),
    le_add_of_nonneg_left t⟩

variable {h : Hall K} {x : K4}

theorem via_frame {τ k} (g : Polder.Gauge h x τ k) :
    length h x τ ≤ 6 * size k := by
  have t : |dR h x τ| ≤ size k := by
    rw [← g.radial, ← size_k]
    exact (size_snd_le _).trans (size_snd_le _)
  unfold length
  karith [g.physical, t]

variable [AxK.Theory] [ArcTheory]

namespace Safe

variable {m n : Steer} {l : Bool}

theorem climb (a : Safe x) (h τ) :
    |dz x τ| ≤ 5 * length h x τ :=
  (Staff.dz_bound a.1 a.2 τ).trans
    (mul_le_mul_of_nonneg_left (measures h x τ).2.1 (by norm_num))

theorem aiming (a : Safe x) (hm : m.Firm) (h l τ) :
    |aim h x m l τ| ≤ 51 * length h x τ := by
  rw [aim_abs]
  ksolve [hm.1, a.climb h τ, hm.2, (measures h x τ).2.2]

theorem reaim (a : Safe x) {δ} (hm : m.Within n δ) (h l τ) :
    |aim h x m l τ - aim h x n l τ| ≤ 6*δ * length h x τ := by
  rw [aim, aim, ← mul_sub, abs_mul, sigil_abs, one_mul, sub_sub_sub_comm,
    ← sub_mul, ← sub_mul, show -m.r - -n.r = -(m.r - n.r) by karith] -- negative of r difference
  ksolve [hm.1, a.climb h τ, hm.2, (measures h x τ).2.2]

/-! ### Ray testing -/

omit [GenericTheory] in
theorem ray_test (a : Safe x) (hs : 0 < h.s) :
    dR h x (h.s • ray x) = 1 ∧ dz x (h.s • ray x) = 0 := by
  constructor
  · rw [dR, (Staff.hol_R h a.1).difZ_dir_smul]
    exact congrArg (h.s * ·) (Staff.dR_ray h a.1) |>.trans (mul_inv_cancel₀ hs.ne')
  · rw [dz, (Staff.hol_z a.1 a.2).difZ_dir_smul]
    exact congrArg (h.s * ·) (Staff.dz_ray a.1 a.2) |>.trans (mul_zero _)

omit [GenericTheory] in
theorem ray_aim (a : Safe x) (hs : 0 < h.s) (m l) :
    aim h x m l (h.s • ray x) = sigil l * (-m.b) := by
  rw [aim, (a.ray_test hs).1, (a.ray_test hs).2, mul_zero, mul_one, zero_sub]

theorem ray_length (a : Safe x) (hs : h.s ∈ Ioc 0 1) :
    length h x (h.s • ray x) ≤ 2 := by
  rw [length, (a.ray_test hs.1).1, size_smul, abs_of_pos hs.1]
  ksolve [hs.1, hs.2, Staff.size_ray x]

theorem tangential (a : Safe x) (h : Hall K) (i) :
    length h x (Pi.single i 1 - ray x i • ray x) ≤ 2 := by
  unfold length
  rw [Staff.dR_eq h a.1, dotProduct_sub, dotProduct_single, dotProduct_smul,
    Room.Zones.dot_ray (zero_lt_one.trans_le a.1)]
  simp only [mul_one, smul_eq_mul, sub_self, zero_div, abs_zero, add_zero]
  refine (size_sub_le ..).trans ?_
  rw [size_single, size_k, size_smul]
  ksolve [Staff.ray_unit x i, Staff.size_ray x]

/-! ### Moving extremely little, as in a corner test -/

variable [Request] [Design] [Block] [Grain] {y : K4}

theorem length_le (a : Safe x) (t : Light h) {τ} (ht : size τ ≤ 1) :
    length h x τ ≤ (h.d ^ s 410)⁻¹ := by
  unfold length
  ksolve (dial := t.small) [ht, Staff.dR_bound t.width.1 a.1 τ] with [t.spin]

theorem shift (a : Safe x) (b : Safe y) (t : Light h) (d : size (y-x) ≤ h.d ^ s 650) (τ) :
    |dz y τ - dz x τ| ≤ h.d ^ s 640 * size τ ∧
    |dR h y τ - dR h x τ| ≤ h.d ^ s 640 * size τ := by
  constructor
  · ksolve (dial := t.small) [size_nonneg τ, d, Staff.dz_lip b.1 a.1 b.2 a.2 τ]
  · ksolve (dial := t.small) [size_nonneg τ, d, Staff.dR_lip t.width.1 b.1 a.1 τ] with [t.spin]

theorem drifts (a : Safe x) (b : Safe y) (t : Light h) (d : size (y-x) ≤ h.d ^ s 650)
    (hm : m.Firm) (l τ) :
    length h y τ ≤ 2 * length h x τ ∧
    |aim h y m l τ - aim h x m l τ| ≤ h.d ^ s 635 * length h x τ := by
  obtain ⟨s, r⟩ := a.shift b t d τ
  constructor
  · unfold length
    ksolve (dial := t.small) [size_nonneg τ, r]
  · rw [aim, aim, ← mul_sub, abs_mul, sigil_abs, one_mul,
      sub_sub_sub_comm, ← mul_sub, ← mul_sub]
    ksolve (dial := t.small) [(measures h x τ).2.1, hm.1, s, hm.2, r]

end Safe
end

/-! ## Measurement of a differential -/

variable [Grain]

/-- The pairing reads off `f`, up to a factor. We specify
the location at which to evaluate tangents and the steering;
these *needn't* be the actual location and geometry used
for `f` on the wall. -/
def Photo (h : Hall K) (x : K4) (m : Steer) (l : Bool) (δ : K) (f : K4 → K) : Prop :=
  ∀ τ, ∃ j ∈ Icc (p^2) (1/p^2),
    |j * f τ - aim h x m l τ| ≤ δ * length h x τ

variable [Request] [Design] [Block]

/-- Fine error. -/
abbrev fine (h : Hall K) := h.d ^ s 355

/-- Coarse error. -/
abbrev coarse (h : Hall K) := h.d ^ s 233

variable {h : Hall K} {x : K4} {m : Steer} {l : Bool} {f g : K4 → K}

namespace Photo

variable [GenericTheory]

omit [Request] [Design] [Block] in
theorem mono {δ δ'} (H : Photo h x m l δ f) (hδ : δ ≤ δ') : Photo h x m l δ' f := by
  intro τ
  obtain ⟨j, hj, u⟩ := H τ
  exact ⟨j, hj, u.trans (mul_le_mul_of_nonneg_right hδ (measures h x τ).1)⟩

theorem widen (H : Photo h x m l (fine h) f) (t : Light h) : Photo h x m l (coarse h) f :=
  H.mono (by ksolve (dial := t.small) [])

/-! ### Positive readings -/

omit [GenericTheory] in
/-- A margin for positivity. -/
theorem gain [Starlight] (H : Photo h x m l (coarse h) f) (t : Light h) {τ U}
    (a : 0 ≤ U)
    (hu : U + h.d ^ s 225 * length h x τ ≤ aim h x m l τ) :
    p^2 * U ≤ f τ := by
  obtain ⟨j, hj, u⟩ := H τ
  have h1 : U ≤ j * f τ := by wks t [hu, u]
  wks [a, h1, hj]

omit [GenericTheory] in
/-- Transferring a margin. -/
theorem send [Starlight] (H : Photo h x m l (coarse h) f)
    (G : Photo h x m l (coarse h) g)
    (t : Light h) {τ U} (ht : length h x τ ≤ (p^30)⁻¹)
    (a : h.d ^ s 212 ≤ U) (hu : U ≤ f τ) :
    p^5 * U ≤ g τ := by
  rw [show p^5*U = p^2*(p^3*U) by karith]
  refine G.gain t (by wks t [a]) ?_
  obtain ⟨j, hj, u⟩ := H τ
  have h1 : p^2 * U ≤ j * f τ :=
    mul_le_mul hj.1 hu (by wks t [a]) (by wks [hj.1])
  wks t [h1, u, ht, a]

variable [AxK.Theory] [ArcTheory]

theorem bound [Starlight] (H : Photo h x m l (coarse h) f)
    (t : Light h) (a : Safe x) (hm : m.Firm) (τ) :
    |f τ| ≤ length h x τ / p^3 := by
  obtain ⟨j, hj, u⟩ := H τ
  have k : |j * f τ| ≤ 52 * length h x τ := by
    wks t [u, a.aiming hm h l τ]
  rw [abs_mul] at k
  wks [k, hj.1]

theorem blur (H : Photo h x m l (fine h) f)
    (t : Light h) (a : Safe x) {n} (k : m.Within n (h.d ^ s 243)) :
    Photo h x n l (h.d ^ s 238) f := by
  intro τ
  obtain ⟨j, hj, u⟩ := H τ
  exact ⟨j, hj, (abs_sub_le ..).trans ((add_le_add u (a.reaim k h l τ)).trans
    (by ksolve (dial := t.small) [(measures h x τ).1]))⟩

theorem return_box {y} (H : Photo h y m l (h.d ^ s 238) f)
    (t : Light h) (a : Safe x) (b : Safe y)
    (d : size (y-x) ≤ h.d ^ s 650) (hm : m.Firm) :
    Photo h x m l (coarse h) f := by
  intro τ
  obtain ⟨j, hj, u⟩ := H τ
  obtain ⟨c, v⟩ := a.drifts b t d hm l τ
  exact ⟨j, hj, (abs_sub_le ..).trans ((add_le_add u v).trans
    (by ksolve (dial := t.small) [c, (measures h x τ).1]))⟩

/-! ### Radial derivative -/

omit [GenericTheory] [AxK.Theory] [ArcTheory] in
theorem scale (t : Light h) : h.s ∈ Ioc 0 1 :=
  ⟨t.width.1, t.width.2.trans (by norm_num)⟩

theorem ray_abs (H : Photo h x m true (fine h) f)
    (t : Light h) (a : Safe x) :
    ∃ j ∈ Icc (p^2) (1/p^2),
      |j * f (h.s • ray x) - -m.b| ≤ fine h * 2 := by
  obtain ⟨j, hj, u⟩ := H (h.s • ray x)
  rw [a.ray_aim t.width.1, show sigil true = 1 from rfl, one_mul] at u
  exact ⟨j, hj,
    u.trans (mul_le_mul_of_nonneg_left (a.ray_length (scale t)) (pow_nonneg t.dpos.le _))⟩

variable [Starlight]

theorem ray_turn (H : Photo h x m true (fine h) f)
    (t : Light h) (a : Safe x) (hm : m.Firm)
    {z : K} (hz : 0.4*z^2 ≤ m.b * z) :
    let r := f (h.s • ray x)
    |r| ≤ (p^6)⁻¹ ∧
    (h.d ^ s 305 ≤ |z| → z*r < 0) ∧ (ep ≤ |z| → p^6 ≤ |r|) := by
  obtain ⟨j, hj, u⟩ := H.ray_abs t a
  set r := f (h.s • ray x)
  have pos : 0 < j := by wks [hj.1]
  refine ⟨?_, fun big => ?_, fun big => ?_⟩
  · have k : |j*r| ≤ 2 := by wks t [u, hm.2]
    rw [abs_mul, abs_of_pos pos] at k
    wks [hj.1, k]
  · have e := mul_le_mul_of_nonneg_right u (abs_nonneg z)
    rw [← abs_mul, sub_mul, neg_mul, mul_assoc, mul_comm r z] at e
    have v : j*(z*r) < 0 := by wks t [e, big, hz]
    exact neg_of_mul_neg_right v pos.le
  · have b : 0.4*ep ≤ |m.b| := by
      have v : 0.4*|z|^2 ≤ |m.b| * |z| := by
        rw [sq_abs, ← abs_mul]
        exact hz.trans (le_abs_self _)
      wks [big, v]
    have k : 0.3*ep ≤ |j*r| := by wks t [u, b]
    rw [abs_mul, abs_of_pos pos] at k
    wks [hj.2, k]

end Photo

/-! ## Measuring a depth -/

open Room (Pin)

/-!
We use the meridian estimates (Merlin). The determinant
and inverse estimates suffice for the readings themselves;
then by linearity we also get estimates for the normalized
gradient components, away from the turn.
-/

section
variable {g : Pin → K} {y : Pin} [ArcTheory]
section
omit [Grain] [Request] [Design] [Block]

theorem flux_smul (hg : HolAt g y) (r τ) :
    flux g y (r • τ) = r * flux g y τ := by
  simpa [flux] using hg.difZ_dir_smul r (0, τ)

theorem flux_sub (hg : HolAt g y) (τ σ) :
    flux g y (τ-σ) = flux g y τ - flux g y σ := by
  simpa [flux] using hg.difZ_dir_sub (0, τ) (0, σ)
end

variable [GenericTheory] [AxK.Theory] [Starlight]

theorem Photo.normal (H : Photo h y.2 m true (fine h) (flux g y))
    (t : Light h) (a : Safe y.2) (hm : m.Firm)
    {z : K} (hz : 0.4*z^2 ≤ m.b * z)
    (big : ep ≤ |z|) (hg : HolAt g y) (i) :
    |flux g y (Pi.single i 1) / flux g y (ray y.2) - ray y.2 i| ≤ 1e-18 := by
  have b := (H.ray_turn t a hm hz).2.2 big
  rw [flux_smul hg, abs_mul, abs_of_pos t.width.1] at b
  have l : (p^8)⁻¹ ≤ |flux g y (ray y.2)| := by wks t [b]
  have n : 0 < |flux g y (ray y.2)| := by wks [l]
  rw [div_sub' (abs_pos.mp n), abs_div, div_le_iff₀ n,
    mul_comm (flux g y (ray y.2)),
    ← flux_smul hg, ← flux_sub hg]
  refine ((H.widen t).bound t a hm _).trans ?_
  wks [l, a.tangential h i]

end

omit [Request] [Design] [Block] in
theorem exact_aim {τ k} (g : Polder.Gauge h x τ k) (w z l) :
    aim h x (course w z) l τ =
      sigil l * (radialDot p w (z.1 1) z.2 * (- k.2.1 2)
        - K.cos (z.1 1) * K.sin z.2 * k.2.2) := by
  rw [aim, ← g.radial, ← g.vertical, neg_mul, ← mul_neg]
  rfl

variable [Starlight]

theorem orient [GenericTheory]
    (t : Light h) {τ w z k} {v : Param K}
    (gh : Polder.Gauge h x τ k)
    (d : Merlin.Dual p (h.d ^ s 385) w (z.1 1) z.2 v k)
    (m : meridianDet p w (z.1 1) z.2 ∈ Icc (p^2) (1/p^2))
    (l) :
    |meridianDet p w (z.1 1) z.2 * (sigil l * v.1 1)
      - aim h x (course w z) l τ| ≤ fine h * length h x τ := by
  rw [exact_aim gh, mul_left_comm, ← mul_sub, abs_mul, sigil_abs, one_mul]
  set j := meridianDet p w (z.1 1) z.2
  have hj : 0 < j := by wks [m.1]
  have b := mul_le_mul_of_nonneg_left d.aperture hj.le
  change j * |_ - _ / j| ≤ _ at b
  rw [← abs_of_pos hj, ← abs_mul, abs_of_pos hj,
    mul_sub, mul_div_cancel₀ _ hj.ne'] at b
  exact b.trans (by unfold length; wks t [size_nonneg k, gh.length, hj, m.2])

end Compass

open Compass Zinc Roads Silo
open Room (Pin)
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Light

namespace Kit
variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Zoom] [Starlight]
variable [AddressBook] [Recipe] [Guidebook]

variable {b : Brochure} (k : Kit b)
include k

variable {x : Pin} {w : Copy} {e : Bool} {z : Param K}

theorem safe (hz : z ∈ Course.sheet p) (hx : Place b w e z x) : Safe x.2 :=
  ⟨(by norm_num : (1:K) ≤ 2).trans (k.radius hz hx).1,
   (by norm_num : (0.1:K) ≤ 0.78).trans (k.hemisphere hz hx).1⟩

variable [GenericTheory] [ArcTheory] [AxK.Theory]

theorem photo (hz : z ∈ Course.sheet p) (hx : Place b w e z x)
    {l} {f : K4 → K}
    (h : ∀ u, f (vec b w e x.1 z u) = sigil l * u.1 1) :
    Photo b.hall x.2 (course w z) l (Compass.fine b.hall) f := by
  intro τ
  obtain ⟨u, rfl⟩ := k.onto hz w e x.1 τ
  have a := k.read k.fine hz hx
  rw [h]
  exact ⟨_, a.meridian, orient k.light (k.gauge hz hx u)
    (a.dual u) a.meridian l⟩

/-! ## Near a movement -/

theorem vec_bound (hz : z ∈ Course.sheet p) (hx : Place b w e z x) (u) :
    length b.hall x.2 (vec b w e x.1 z u) ≤
      6 * (size u / p^6) := by
  have v := ((k.read k.fine hz hx).dual u).upper
  exact (via_frame (k.gauge hz hx u)).trans
    (mul_le_mul_of_nonneg_left v (by norm_num))

theorem almost (hz : z ∈ Course.sheet p) (hx : Place b w e z x)
    {u : Param K} {r : K} (hu : size (u - (0, r)) ≤ p^100) :
    length b.hall x.2 (vec b w e x.1 z u - vec b w e x.1 z (0, r)) ≤ p^90 := by
  unfold vec
  rw [← (k.hol_place hz w e x.1).difZ_dir_sub]
  exact (k.vec_bound hz hx (u-(0, r))).trans (by wks [hu])

end Kit

/-! ### Rates -/

namespace Compass

variable [Zoom] [Grain]

structure Runs (h : Hall K) (x : K4) (m : Steer) (τ : K4) (r : K) (δ : K) : Prop where
  climb : |dz x τ - r * (-m.b)| ≤ δ
  drop : |dR h x τ - r * m.r| ≤ δ
  speed : length h x τ ≤ 60*|r| + δ

namespace Runs
variable [Starlight] {m n : Steer} {h : Hall K} {x τ : K4} {r : K}

theorem amend (H : Runs h x m τ r (p^80))
    (g : m.Within n (p^80)) (hr : |r| ≤ 12) :
    Runs h x n τ r (p^70) where
  climb := by
    refine (abs_sub_le ..).trans ((add_le_add H.climb le_rfl).trans ?_)
    rw [← mul_sub, abs_mul]
    wks [hr, g.2]
  drop := by
    refine (abs_sub_le ..).trans ((add_le_add H.drop le_rfl).trans ?_)
    rw [← mul_sub, abs_mul]
    wks [hr, g.1]
  speed := by wks [H.speed]

variable [Request] [Design] [Block] [GenericTheory] [AxK.Theory] [ArcTheory]

theorem move (H : Runs h x m τ r (p^70)) (t : Light h)
    (a : Safe x) {y} (b : Safe y) (d : size (y-x) ≤ h.d ^ s 650)
    (hr : |r| ≤ 12) :
    Runs h y m τ r (p^60) := by
  obtain ⟨c, e⟩ := a.shift b t d τ
  have q : size τ ≤ 1000 := by
    wks [hr, H.speed, (measures h x τ).2.1]
  refine ⟨(abs_sub_le ..).trans ((add_le_add c H.climb).trans (by wks t [q])),
    (abs_sub_le ..).trans ((add_le_add e H.drop).trans (by wks t [q])), ?_⟩
  have s := H.speed
  unfold length at s ⊢
  wks t [q, e, s]

end Runs
end Compass

namespace Kit
variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Zoom] [Starlight]
variable [AddressBook] [Recipe] [Guidebook] [GenericTheory] [ArcTheory] [AxK.Theory]
variable {b : Brochure} (k : Kit b)
include k
variable {x : Pin} {w : Copy} {e : Bool} {z : Param K}

theorem runs (hz : z ∈ Course.sheet p) (hx : Place b w e z x)
    {u : Param K} {r : K} (hu : size (u - (0, r)) ≤ p^100) (hr : |r| ≤ 12) :
    Runs b.hall x.2 (course w z) (vec b w e x.1 z u) r (p^80) := by
  let f := path b w e x.1
  let v := difZ f z u
  have hb := band_of_sheet hz
  have g : Polder.Gauge _ _ _ v := k.gauge hz hx u
  have h := k.read k.fine hz hx
  have s : size (v - r • f.speed z) ≤ p^90 := by
    have hol : HolAt f z := k.hol w e x.1 hb
    unfold v Course.speed
    rw [← hol.difZ_dir_smul, ← hol.difZ_dir_sub, show r • ((0, 1) : Param K) = (0, r) by simp]
    exact ((h.dual _).upper).trans (by wks [hu])

  have vd : size (v - r • orbitDot p w z) ≤ p^80 := by
    have a := ((k.arm w e).ready x.1).var z (0, 1) hb (size_prod_le
      (by rw [size_zero]; exact zero_le_one)
      (by rw [size_k, abs_one]))
    rw [orbitVar_time] at a
    refine (size_sub_le_size_sub_add_size_sub ..).trans ((add_le_add s le_rfl).trans ?_)
    rw [← smul_sub, size_smul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (abs_nonneg r))).trans
      (by wks k.light [hr])

  have vd' := (size_snd_le _).trans vd
  constructor
  · have c := (abs_apply_le_size _ 2).trans ((size_fst_le _).trans vd')
    have endrate : (orbitDot p w z).2.1 2 = -(course w z).b := unitDot_last ..
    rw [← g.vertical, ← endrate]
    exact c
  · rw [← g.radial, ← size_k]
    have d := (size_snd_le _).trans vd'
    exact d
  · have t := size_le_size_sub_add v (r • f.speed z)
    rw [size_smul] at t
    have m : size (f.speed z) ≤ 10 := h.wing.speed
    exact (via_frame g).trans (by wks [s, t, m])

end Kit

end

/-! ## Single-year measurement

Here we assume a meter (for just one year), meaning that the
probe reads true where we need it, including at differential level.

We obtain:

* The dial claims, in particular an estimate for the normal.
* The existence of a trial velocity — strictly entering the very
  sleeve we're standing in — using our allowed perturbations from
  the exact trajectory.
* Crossing claims at a contact of both wall sleeves.
-/

section
open Ultra ZoomCalc

open Set
open Zinc hiding depth
open Roads Compass Silo
open Room (Pin)
open Room.Zones (ray)
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Light

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Zoom]

variable {f : Aiming} {b : Brochure} {w v : Copy} {x : Pin} {l j e a : Bool} {z t : Param K}

theorem Meter.latch (m : Meter f b) (hz : sight z) (hx : Place b w e z x)
    (h : |probe f b w l x| ≤ p^600) : Latch b w x l e z where
  in_sight := hz
  place := hx
  close := by rw [← m.angle hz hx]; exact h

variable [Starlight]

namespace Latch

public theorem edge (h : Latch b w x l e z) : Edge w l (z.1 1) :=
  h.close.trans (by wks [])

public theorem sheet (h : Latch b w x l e z) : z ∈ Course.sheet p :=
  h.in_sight.sheet

public theorem clear (h : Latch b w x l e z) : Clear w (-p^5) 1.15 z := by
  refine ⟨?_, h.in_sight.2⟩
  rw [h.edge.depth_eq]
  wks [h.close]

theorem gap (h : Latch b w x l e z) (g : Latch b v x l a t) :
    |Merlin.gap p w z - Merlin.gap p v t| ≤ p^500 := by
  unfold Merlin.gap
  rw [lip_gap w v l]
  wks [h.close, g.close]

/-- Near the turn, the motion must already be in the
coordinated direction. This is how we use the hoist. -/
theorem leaves (h : Latch b w x l e z) (k : Light b.hall) {r}
    (g : Out w (leanRoom b) z r) (ht : |z.2| ≤ p^8) :
    0.001 ≤ r * dir w l := by
  have o := g.2
  rw [h.edge.launch, leanRoom, sub_neg_eq_add, mul_add, ← mul_assoc, ← mul_assoc] at o
  have u : -0.0001 ≤ r * dir w l := by wks k [g.1, o, ht]
  have a : 0.001 ≤ |r * dir w l| := by rw [abs_mul, dir_abs, mul_one]; exact g.1.1
  wks [u, a]

end Latch

variable [AddressBook] [Recipe] [Guidebook]

namespace Kit

variable (k : Kit b)
include k

/-- Particularly near the waist. -/
public theorem waist (h : Latch b w x l e z) (hu : u x.2 ≤ 0.39)
    (hr : |b.hall.R x.2 - 0.116| ≤ ep) :
    l = true ∧ 0.12 ≤ u x.2 ∧
    (b.hall.R x.2 ≤ 0.116 - 0.31*ep → z.2 ≤ -ep) := by
  obtain ⟨a, _, r⟩ := k.align h.sheet h.place
    (hu.trans (by norm_num)) (by wks [hr])
  have h' : l = true := by
    cases l
    · exfalso; wks [hu, a, h.edge.high_side]
    rfl
  exact ⟨h', by wks [h.edge.angle, a], fun ht => by wks [r, ht]⟩

variable [GenericTheory]

/-- Geometry of the pair at the same point. -/
public theorem touch (hz : z ∈ Course.sheet p) (hx : Place b .plus e z x)
    (ht : t ∈ Course.sheet p) (hy : Place b .minus a t x) :
    Merlin.Touch p (p^500) (path b .plus e x.1) (path b .minus a x.1) z t := by
  refine (k.merlin k.coarse).touch (k.fit k.coarse ..) (k.fit k.coarse ..) hz ht ?_
  rw [k.state_eq hz hx, k.state_eq ht hy, sub_self, size_zero]
  exact pow_nonneg positive_p.le _

theorem cross (h : Latch b .plus x l e z) (g : Latch b .minus x j a t) :
    l = j ∧ Merlin.Cross p (p^500) (path b .plus e x.1) (path b .minus a x.1) z t := by
  have d := k.touch h.sheet h.place g.sheet g.place
  obtain rfl := h.edge.side_eq g.edge (d.aperture.trans (by wks []))
  exact ⟨rfl, d.cross (h.gap g)⟩

variable [ArcTheory] [AxK.Theory]

/-- Speed in the first, read through the second. -/
theorem crossing (ne : w ≠ v)
    (h : Latch b w x l e z) (g : Latch b v x j a t)
    {u} (hu : vec b v a x.1 t u = vec b w e x.1 z (0, 1)) :
    l = j ∧ |z.2| ≤ p^8 ∧ p^20 ≤ w.sign * u.1 1 := by
  have d : size (difZ (path b v a x.1) t u - (path b w e x.1).speed z) ≤ p^500 := by
    rw [Course.speed, (k.gauge g.sheet g.place u).id, (k.gauge h.sheet h.place _).id,
      hu, sub_self, size_zero]
    exact pow_nonneg positive_p.le _
  cases w <;> cases v
  · exact False.elim (ne rfl)
  · obtain ⟨q, c⟩ := k.cross h g
    exact ⟨q, by wks [c.plus], (c.enter d).trans (one_mul _).ge⟩
  · obtain ⟨q, c⟩ := k.cross g h
    change _ ∧ _ ∧ _ ≤ -1 * _
    exact ⟨q.symm, by wks [c.minus], by karith [c.leave d]⟩
  · exact False.elim (ne rfl)

end Kit

variable [GenericTheory] [ArcTheory] [AxK.Theory]

namespace Meter

variable (m : Meter f b)
include m

/-! ### Obtaining the readings -/

theorem photo (hz : sight z) (hx : Place b w e z x) (l) :
    Photo b.hall x.2 (course w z) l (fine b.hall) (flux (probe f b w l) x) :=
  m.kit.photo hz.sheet hx (m.read hz hx l)

public theorem dial : Dial f b where
  turn {w _ _ _} hz hx :=
    (m.photo hz hx true).ray_turn m.kit.light (m.kit.safe hz.sheet hx)
      (firm w hz.band) (faces w hz.band)
  normal {w _ _ _} hz hx ht i :=
    (m.photo hz hx true).normal m.kit.light (m.kit.safe hz.sheet hx)
      (firm w hz.band) (faces w hz.band) (ht.trans (le_abs_self _)) (m.hol ..) i

/-! ### Finding a trial velocity -/

omit [Starlight] [AddressBook] [Recipe] [Guidebook] [GenericTheory] [ArcTheory] [AxK.Theory] in
theorem outward (w : Copy) (z : Param K) :
    ∃ r, Out w (leanRoom b) z r ∧ |r| ≤ 0.01 := by
  have p : 0 < leanRoom b := pow_pos m.kit.light.dpos _
  rcases le_total (hoist Zinc.p w (z.1 1)) z.2 with h|h
  · exact ⟨0.01, ⟨by constructor <;> norm_num, by karith [p, h]⟩, by norm_num⟩
  · exact ⟨-0.01, ⟨by constructor <;> norm_num, by karith [p, h]⟩, by norm_num⟩

theorem trial (h : Latch b w x l e z) :
    ∃ τ, Try b w x τ ∧
      length b.hall x.2 τ ≤ 1 ∧ p^100 ≤ flux (probe f b w l) x τ := by
  obtain ⟨r, g, hr⟩ := m.outward w z
  let u : Param K := (Pi.single 1 (sigil l * p^100), r)
  have hu : size (u - (0, r)) ≤ p^100 := by
    have hp : 0 ≤ p^100 := pow_nonneg positive_p.le _
    apply size_prod_le
    · simp only [u, Prod.fst_sub, sub_zero]
      rw [size_single, size_k, abs_mul, sigil_abs, one_mul, abs_of_nonneg hp]
    · simpa [u, size_zero] using hp
  refine ⟨vec b w e x.1 z u, ⟨e, z, h.clear, h.place, r, g, u, hu, rfl⟩,
    ((m.kit.runs h.sheet h.place hu g.1.2).speed).trans (by wks [hr]), ?_⟩
  rw [m.read h.in_sight h.place]
  simp only [u, Pi.single_eq_same]
  rw [← mul_assoc, ← pow_two, sigil_sq, one_mul]

/-! ### Reading a crossing -/

/-- The coordinated direction pays. -/
theorem aimed (ne : w ≠ v)
    (h : Latch b w x l e z) (g : Latch b v x j a t) :
    l = j ∧ |z.2| ≤ p^8 ∧
    p^20 ≤ dir w l * flux (probe f b v j) x (vec b w e x.1 z (0, 1)) := by
  obtain ⟨u, hu⟩ := m.kit.onto g.sheet v a x.1 (vec b w e x.1 z (0, 1))
  obtain ⟨rfl, c, d⟩ := m.kit.crossing ne h g hu
  refine ⟨rfl, c, ?_⟩
  rw [← hu, m.read g.in_sight g.place, ← sigil_dir, mul_mul_mul_comm,
    ← pow_two, sigil_sq, one_mul]
  exact d

omit [Guidebook] [GenericTheory] [AxK.Theory] in
theorem rate (h : Latch b w x l e z) (v j r) :
    flux (probe f b v j) x (vec b w e x.1 z (0, r)) =
    r * flux (probe f b v j) x (vec b w e x.1 z (0, 1)) := by
  rw [← flux_smul (m.hol ..)]
  unfold vec
  rw [← (m.kit.hol_place h.sheet ..).difZ_dir_smul]
  simp

public theorem hinge : Hinge f b := by
  intro w v e a z t x l j ne hz hx hd ht hy hc
  have bnd : b.hall.d ^ s 239 ≤ p^600 := by wks m.kit.light []
  have h := m.latch hz hx (hd.trans bnd)
  have g := m.latch ht hy (hc.trans bnd)
  obtain ⟨rfl, _, d⟩ := m.aimed ne h g
  refine ⟨rfl, (pow_pos positive_p 20).trans_le ?_⟩
  rw [← m.rate h] at d
  exact d

/-- Survives variation of speed. -/
theorem exact_cross (ne : w ≠ v)
    (h : Latch b w x l e z) (g : Latch b v x j a t)
    {r} (hr : Out w (leanRoom b) z r) :
    p^21 ≤ flux (probe f b v j) x (vec b w e x.1 z (0, r)) := by
  obtain ⟨_, c, d⟩ := m.aimed ne h g
  have v := mul_le_mul (h.leaves m.kit.light hr c) d (pow_nonneg positive_p.le _)
    ((by norm_num : (0:K) ≤ 0.001).trans (h.leaves m.kit.light hr c))
  have s : dir w l ^ 2 = 1 := by rw [← sq_abs, dir_abs, one_pow]
  rw [← mul_assoc, mul_assoc r _ (dir w l), ← pow_two, s, mul_one] at v
  rw [m.rate h]
  exact (le_trans (by wks []) v)

/-- A test vector, despite its possible perturbation,
strictly enters the other sleeve (at contact). -/
theorem crossing (ne : w ≠ v)
    (h : |probe f b w l x| ≤ p^600) (g : Latch b v x j a t)
    {τ} (ht : Try b w x τ) :
    length b.hall x.2 τ ≤ 1000 ∧ p^22 ≤ flux (probe f b v j) x τ := by
  obtain ⟨e, z, hz, hx, r, o, u, hu, rfl⟩ := ht
  have l := m.latch (hz.sight le_rfl) hx h
  have e0 := (m.kit.runs l.sheet hx hu o.1.2).speed
  have e1 := m.exact_cross ne l g o
  have e2 := m.kit.almost l.sheet hx hu
  have e3 := ((m.photo g.in_sight g.place j).widen m.kit.light).bound m.kit.light
    (m.kit.safe g.sheet g.place) (firm v g.in_sight.band)
    (vec b w e x.1 z u - vec b w e x.1 z (0, r))
  rw [flux_sub (m.hol ..)] at e3
  exact ⟨e0.trans (by wks [o.1]), by wks [e1, e2, e3]⟩

end Meter

end

/-! ## Slope tests near contacts

Now we use the signal hypotheses.
We give single-slot slope arguments, then handle pairs.

* The sign of entering a sleeve can be detected by an
  approximate formula with known errors (`Photo`).
  Here we get such readings across the nudge; and for
  minute separations we use it in such a way that
  the physical tangent vector itself can stay fixed,
  in spite of the disparity of angular and radial scales.
* We use this to propagate positivity of an actual
  derivative, both days or across a box.
* Thus we can do corner tests. In particular an inward
  trial vector will work at every point of the box.
* There are also tests of orientations, notably negative
  slope on top and positive in a polar trough.
* For the wall-wall crossing one uses a meter within-day,
  then propagates. For wall-bridge there are two sorts
  of inequalities, complementary. We directly need
  the measurements of the differential; we also need to
  control vectors of movement. In particular there's a
  sign which comes from having correctly located splits
  relative to crossings (`Meets`, see `Aster`).
-/

section
open Ultra ZoomCalc

open Set
open Zinc hiding depth
open Roads Compass Silo
open Room (Pin)
open Room.Zones (ray)
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Light

section

variable [Zoom]

/-! ## Significance -/

variable [Grain]

theorem paid {a : K} {n : ℕ} (h : p^n ≤ |a|) : Low 0 a := by
  have u : Low 0 (p^n) := by
    rw [p, ← map_pow]
    exact (ExactPrice.real (pow_pos Grain.pos n).ne').low
  exact u.of_abs_le (by rwa [abs_of_pos (pow_pos positive_p n)])

theorem paid_pos {a : K} {n : ℕ} (h : p^n ≤ a) : 0 < a ∧ Low 0 a :=
  ⟨(pow_pos positive_p n).trans_le h, paid (h.trans (le_abs_self a))⟩

end

/-! ## Near positions -/

variable [Request] [Design] [Block] [Zoom]

/-- Particularly close, as for a box. -/
def Minute (h : Hall K) (x y : Pin) : Prop :=
  size (y.2-x.2) ≤ h.d ^ s 650

variable [Grain]

section
variable {h : Hall K}

theorem minute_self [GenericTheory] (l : Light h) (x) : Minute h x x := by
  unfold Minute
  rw [sub_self, size_zero]
  exact pow_nonneg l.dpos.le _

variable {z t : Param K}

omit [Grain] in
public theorem Near.symm (n : Near h z t) : Near h t z :=
  ⟨by rw [abs_sub_comm]; exact n.angle,
    by rw [abs_sub_comm]; exact n.time⟩

theorem Near.steer [Starlight] (n : Near h z t)
    (l : Light h)
    (hz : z ∈ band p) (ht : t ∈ band p) (w) :
    (course w z).Within (course w t) (h.d ^ s 243) :=
  let g := within w hz ht n.angle n.time
  have d : h.d ^ s 247 / p ≤ h.d ^ s 243 := by wks l []
  ⟨g.1.trans d, g.2.trans d⟩

end

/-! ## Setting the probes up for measurement -/

variable [Forecast] [Factory]
variable [Peaks] [PiecerAll] [Iron]

namespace Signal

variable {f : Aiming} {c : Coupon} (g : Signal f c)
include g
variable {w : Copy} {q : Query} {x y : Pin} {d e : Bool} {z : Param K}

theorem kit (d) : Kit (c.day d) := (g.meter d).kit

theorem light : Light c.y.hall :=
  (g.hall false) ▸ (g.kit false).light

theorem site (hz : z ∈ band p) (hx : Place (c.day d) w e z x) :
    Site c.y.hall w e z x.2 := g.hall d ▸ (g.packed d).site hz hx

/-- The slope is simply that of the probe. -/
theorem slope [ArcTheory] (w : Copy) (q d α x) :
    (reply c w.token q).slope d α x = flux (probe f (c.day d) w (sideOf f c w q)) x := by
  funext τ
  unfold Reply.slope Reply.Z
  rw [g.picks.D, g.picks.E]
  have u := ((g.meter d).hol w (sideOf f c w q) x).hasDifZ (0, τ)
  exact ((u.sub (.const (α * width (c.day d)))).congr_value (sub_zero _)).difZ

/-! ### Measurements across the nudge -/

variable [Starlight]
variable (o : Due c q w.token)
include o

theorem close (hx : x ∈ nudge c.y.hall q) (d) :
    |probe f (c.day d) w (sideOf f c w q) x| ≤ p^600 :=
  ((g.spot o).small d hx).trans (by wks g.light [])

theorem pose (d) (hx : x ∈ nudge c.y.hall q) :
    ∃ e z, Latch (c.day d) w x (sideOf f c w q) e z := by
  obtain ⟨e, z, hz, h⟩ := (g.spot o).chart d hx
  exact ⟨e, z, (g.meter d).latch hz h (g.close o hx d)⟩

public theorem center (d) : ∃ e z, Latch (c.day d) w q.x (sideOf f c w q) e z :=
  g.pose o d (.inl rfl)

theorem box_in (h : y ∈ box c.y.hall q) : y ∈ nudge c.y.hall q := by
  obtain ⟨_, _, z⟩ := g.center o false
  exact .inr (.inl ⟨(g.site z.in_sight.band z.place).far, h.2⟩)

variable [AddressBook] [Recipe] [Guidebook]

theorem safe (hx : x ∈ nudge c.y.hall q) : Safe x.2 := by
  obtain ⟨_, _, z⟩ := g.pose o false hx
  exact (g.kit false).safe z.sheet z.place

variable [GenericTheory] [ArcTheory] [AxK.Theory]

section

variable (hx : x ∈ nudge c.y.hall q)
  (l : Latch (c.day d) w x (sideOf f c w q) e z)
include hx l

/-- A moderately accurate reading using *this* course,
but the measures at y. -/
theorem mobile
    (hy : y ∈ nudge c.y.hall q) (d' α) :
    Photo c.y.hall y.2 (course w z) (sideOf f c w q) (c.y.hall.d ^ s 238)
      ((reply c w.token q).slope d' α y) := by
  obtain ⟨t, _, hp, n⟩ := g.slide d' hx l.in_sight l.place hy
  obtain ⟨a, b, _⟩ := (g.spot o).range hx l.in_sight l.place
  have s : sight t := ⟨by wks g.light [a, n.angle], by wks g.light [b, n.time]⟩
  rw [g.slope]
  have p := (g.meter d').photo s hp (sideOf f c w q)
  rw [g.hall] at p
  exact p.blur g.light (g.safe o hy) (n.symm.steer g.light s.band l.in_sight.band w)

/-- A coarse reading. Throughout the nudge, one can freeze the
steering; between points very close one can also freeze the tangent
measures. So we actually allow three locations:
x (for steering), u (for tangent measures), y (for the answer). -/
theorem reading
    {u} (hu : u ∈ nudge c.y.hall q)
    (hy : y ∈ nudge c.y.hall q)
    (m : Minute c.y.hall u y)
    (d' α) :
    Photo c.y.hall u.2 (course w z) (sideOf f c w q) (coarse c.y.hall)
      ((reply c w.token q).slope d' α y) :=
  (g.mobile o hx l hy d' α).return_box g.light
    (g.safe o hu) (g.safe o hy) m (firm w l.in_sight.band)

end

/-- Propagate a positive reading between days and over a very
small region. The margin `p^100` will be common to all our
applications (small even on the scale of physical angular
significance, but much larger than the measurement error). -/
theorem send
    (hx : x ∈ nudge c.y.hall q)
    {τ} (ht : length c.y.hall x.2 τ ≤ 1000)
    (s : p^100 ≤ flux (probe f (c.day d) w (sideOf f c w q)) x τ)
    (hy : y ∈ nudge c.y.hall q)
    (m : Minute c.y.hall x y)
    (d' α) :
    p^110 ≤ (reply c w.token q).slope d' α y τ := by
  obtain ⟨_, _, l⟩ := g.pose o d hx
  have u := g.reading o hx l hx hx (minute_self g.light x) d 0
  rw [g.slope] at u
  exact le_trans (by wks []) (u.send (g.reading o hx l hx hy m d' α)
    g.light (by wks [ht]) (by wks g.light []) s)

/-! ### Corner test -/

theorem slow (hx : x ∈ nudge c.y.hall q)
    {τ} (ht : size τ ≤ 1)
    (d α) :
    |(reply c w.token q).slope d α x τ| ≤ (bite c.y.hall)⁻¹ := by
  obtain ⟨_, _, l⟩ := g.pose o d hx
  have a := g.safe o hx
  have u := g.reading o hx l hx hx (minute_self g.light x) d α
  unfold bite
  exact (u.bound g.light a (firm w l.in_sight.band) τ).trans
    (by wks g.light [a.length_le g.light ht])

omit o [AddressBook] [Recipe] [Guidebook] [GenericTheory] [ArcTheory] [AxK.Theory] in
theorem bite_margin : bite c.y.hall ≤ p^110 := by
  unfold bite; wks g.light []

public theorem corner : CurrentCorner c.y.hall q (reply c w.token q) where
  lip d _ _ _ _ hy ht := g.slow o (g.box_in o hy) ht d _
  trial := by
    obtain ⟨_, _, l⟩ := g.center o false
    obtain ⟨τ, r, u, s⟩ := (g.meter false).trial l
    rw [g.hall] at u
    rw [g.picks.test]
    refine ⟨τ, ⟨false, r⟩, (measures ..).2.1.trans u, ?_⟩
    intro d α _ y hy
    exact g.bite_margin.trans (g.send o (.inl rfl)
      (u.trans (by norm_num)) s (g.box_in o hy) hy.2 d α)

/-! ### Ray signs -/

omit o in
theorem ray_sign (l : Latch (c.day d) w x true e z) (ht : ep ≤ |z.2|) :
    let r := flux (probe f (c.day d) w true) x (c.y.hall.s • ray x.2)
    z.2 * r < 0 ∧ p^6 ≤ |r| := by
  obtain ⟨_, s, t⟩ := (g.meter d).dial.turn l.in_sight l.place
  unfold roll at s t
  rw [g.hall] at s t
  exact ⟨s (le_trans (by wks g.light []) ht), t ht⟩

theorem falling (h : Top c.y.hall q) (d α) :
    let r := (reply c w.token q).slope d α q.x (c.y.hall.s • ray q.x.2)
    r < 0 ∧ Low 0 r := by
  obtain ⟨_, z, l⟩ := g.center o d
  have a := ((g.spot o).range (.inl rfl) l.in_sight l.place).2.2.2 h
  dsimp only
  rw [g.slope]
  rw [((g.spot o).top h).2] at l ⊢
  obtain ⟨s, t⟩ := g.ray_sign l (by wks [a])
  exact ⟨neg_of_mul_neg_right s (by wks [a]), paid t⟩

theorem rising (hu : u q.x.2 ≤ 0.39)
    (hr : c.y.hall.R q.x.2 ∈ Icc (0.116-ep) (0.116-0.31*ep)) (d) :
    p^6 ≤ flux (probe f (c.day d) w (sideOf f c w q)) q.x
      (c.y.hall.s • ray q.x.2) := by
  obtain ⟨_, z, l⟩ := g.center o d
  have v := (g.kit d).waist l hu
  rw [g.hall] at v
  obtain ⟨b, _, r⟩ := v (by wks [hr])
  rw [b] at l ⊢
  obtain ⟨s, t⟩ := g.ray_sign l (by wks [r hr.2])
  wks [r hr.2, s, t]

public theorem bore
    (hr : c.y.hall.R q.x.2 ∈ Icc (0.116 - 0.33*ep) (0.116 - 0.31*ep))
    (hu : u q.x.2 ≤ 0.30)
    (hx : x ∈ box c.y.hall q)
    (α) :
    bite c.y.hall ≤ (reply c w.token q).slope false α x (ray q.x.2) := by
  have t := g.rising o (hu.trans (by norm_num)) (by wks [hr]) false
  have v := (g.safe o (.inl rfl)).ray_length
    (show c.y.hall.s ∈ Ioc 0 1 from ⟨g.light.width.1, g.light.width.2.trans (by norm_num)⟩)
  have b := g.send o (.inl rfl) (v.trans (by norm_num))
    ((by wks [] : p^100 ≤ p^6).trans t) (g.box_in o hx) hx.2 false α
  rw [g.slope, flux_smul ((g.meter false).hol ..)] at b
  rw [g.slope]
  exact g.bite_margin.trans (by wks g.light [b])

/-- High queries. -/
public theorem high : CurrentHigh c.y.hall w.token q (reply c w.token q) where
  top h := by rw [g.picks.tag, ite_eq_left h]; exact ⟨rfl, rfl⟩
  polar_only _ := .inl rfl
  lower h := by rw [g.picks.tag, ite_eq_right h]; rfl
  width d _ _ := by rw [g.picks.E]; exact (g.widths d).2
  falling d _ h _ := g.falling o h d _
  rising d _ _ _ h _ := by
    dsimp only
    rw [g.slope]
    exact paid_pos (g.rising o h.2 (by wks [h.1]) d)
  polar_pole h := by cases h

end Signal

end

/-! ## Near the bridge splits

The two directions for crossing are checked differently:

* For movement by a wall, we check a sign and rates that
  specifically pay for entry into a bridge (or mate)
  exposure. The radius needn't move much, but the
  latitude must be decreasing quite distinctly.
* For a mate movement, we can read the wall aperture
  measurement and check its sign and significance.
  A key sign is from which side of a split we're on:
  the mate drives toward the split.

Here are the elementary geometry and slope inequalities.
-/

section
open Ultra ZoomCalc

open Zinc hiding lat
open Set Roads Compass Silo
open Room (Pin)
open scoped Light

variable [Zoom]

theorem link {a b c : K} (h : 0 < a*b) (g : 0 < b*c) : 0 < a*c := by
  have u : 0 < b^2 * (a*c) := by karith [h*g]
  exact pos_of_mul_pos_right u (sq_nonneg b)

variable [Grain]

/-- Localization at one of the splits by the crossing inequalities. -/
def Tone (q : Query) (w : Copy) (z : Param K) :=
  Aster.Meets Grain.p w (z.1 1) z.2 (lat q.x.2)

namespace Tone

variable {q : Query} {w : Copy} {z : Param K}

theorem groove (t : Tone q w z) : Wall.groove q.x.2 := by
  obtain ⟨_, _, k⟩ := t; exact k.window

theorem rates (t : Tone q w z) :
    0.99 ≤ |z.2| ∧
    |(course w z).r| ≤ 0.142 ∧
    0.82 ≤ |(course w z).b| ∧ 0 < (course w z).b * z.2 := by
  obtain ⟨_, _, k⟩ := t; exact ⟨k.travel.1, k.heightRate, k.vertRate⟩

variable [Starlight]
variable {h : Hall K} {x τ : K4} {l : Bool}

/-! ### Incoming (from mate) -/

/-- The signs link up due to where our edge lies
relative to the split. -/
theorem linked (t : Tone q w z)
    (e : Edge w l (z.1 1)) (u : Chorus h q x τ) :
    0 < sigil l * (course w z).b * dz x τ := by
  have r := t.rates.2.2.2
  obtain ⟨g, hg, k⟩ := t
  rw [mul_comm (sigil l), mul_assoc]
  refine link r ?_
  cases l
  · obtain ⟨a, b⟩ := k.high (by wks [e.high_side])
    change 0 < _ * (-1 * _)
    rw [mul_comm] at b
    refine link b ?_
    karith [u.2.2 g hg ⟨a, k.near⟩]
  · obtain ⟨a, b⟩ := k.low (by wks [e.low_side])
    change 0 < _ * (1 * _)
    rw [one_mul]
    exact link (by karith [b]) (u.2.2 g hg ⟨a, k.near⟩)

omit [Starlight] [Grain] in
/-- If the incoming tangent has sufficiently negative
rate ratio, the pairing is clearly signed. -/
theorem signed {a b z r : K} (ha : |a| ≤ 0.142) (hb : 0.82 ≤ |b|)
    (hz : 0 < b*z) (hr : r/z ≤ -0.21) :
    0.02*|z| ≤ -a*z - b*r := by
  have m : 0.82 * |z| ≤ b*z := by
    rw [← abs_of_pos hz, abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have d : b*r ≤ -0.21*(b*z) := by
    have v := mul_le_mul_of_nonneg_left hr hz.le
    have n : z ≠ 0 := right_ne_zero_of_mul hz.ne'
    rw [mul_assoc, mul_div_cancel₀ _ n, mul_comm _ (-0.21)] at v
    exact v
  ksolve [ha, m, d]

theorem incoming (t : Tone q w z)
    (e : Edge w l (z.1 1)) (u : Chorus h q x τ) :
    0.02*|dz x τ| ≤ aim h x (course w z) l τ := by
  rw [aim, mul_sub, ← mul_assoc, ← mul_assoc, mul_neg]
  refine signed ?_ ?_ (t.linked e u) u.2.1
  · rw [abs_mul, sigil_abs, one_mul]; exact t.rates.2.1
  · rw [abs_mul, sigil_abs, one_mul]; exact t.rates.2.2.1

/-! ### Outgoing (from wall) -/

theorem outgoing (t : Tone q w z) {r}
    (s : 0 < z.2 * r) (big : 0.001 ≤ |r|)
    (v : Runs h x (course w z) τ r (p^60)) :
    Wears h x τ := by
  obtain ⟨_, a, b, m⟩ := t.rates
  have u : 0.82*|r| ≤ (course w z).b*r := by
    rw [← abs_of_pos (link m s), abs_mul]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  have d : dz x τ ≤ -0.8*|r| := by
    have h := v.climb
    rw [mul_neg, mul_comm r] at h
    wks [big, h, u]
  have f : dR h x τ ≤ 0.15*|r| := by wks [a, v.drop, big]
  have len := v.speed
  unfold Wears loud
  unfold length at len
  wks [len, d, big, f]

/-- Signing the rate of outward motion in the crossing.
Here we may need to use a nearby pose to determine this. -/
theorem rate (t : Tone q w z)
    {z' : Param K} (ht : |z'.2-z.2| ≤ 0.01)
    {δ r} (hd : δ ≤ p) (o : Out w δ z' r) :
    0 < z.2*r := by
  let u := z'.2 - hoist p w (z'.1 1)
  have near : |u-z.2| ≤ 0.02 := by
    unfold u; wks [ht, hoist_small w (z'.1 1)]
  have a : 0.9 ≤ |u| := by wks [near, t.rates.1]
  have b : 0 < z.2*u := by wks [near, a]
  refine link b ?_
  have k : 0.0009 ≤ |u*r| := by rw [abs_mul]; wks [a, o.1]
  have v : -δ ≤ u*r := by rw [mul_comm]; exact o.2
  wks [k, v, hd]

/-! ### Localization -/

theorem of_window {R}
    (h : Aster.Window p w (z.1 1) z.2 R (zed q.x.2))
    (k : |R - ridge q.x.2| ≤ p^3) : Tone q w z := by
  have y : Bridge.crownYK (zed q.x.2) = lat q.x.2 := by
    unfold zed lat Bridge.crownYK
    rw [abs_abs]
  have t := Starlight.scene.meets h (by rw [Aster.top, y]; exact k)
  rw [y] at t
  exact t

end Tone

end

/-! ## Directions for a pair -/

open Ultra ZoomCalc

open Set
open Zinc hiding depth
open Roads Compass Silo
open Room (Pin)
open Room.Zones (ray)
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Light

variable [Request] [Design] [Forecast] [Block] [Zoom] [Iron] [Grain] [Peaks] [PiecerAll]

/-- This vector works for going in, and continues to work
quite close by. -/
def Lit (c : Coupon) (Y : Token) (q : Query) (x : Pin) (τ : K4) : Prop :=
  ∀ ⦃y⦄, y ∈ nudge c.y.hall q → Minute c.y.hall x y →
    ∀ d, ∀ α ∈ heights, p^110 ≤ (reply c Y q).slope d α y τ

def Separate (c : Coupon) (X Y : Token) (q : Query) : Prop :=
  q.high → ∀ pan, (reply c X q).tag = some pan → (reply c Y q).tag ≠ some pan

/-- Good directions from X to Y. -/
structure StepsIn (c : Coupon) (X Y : Token) (q : Query) : Prop where
  reach : box c.y.hall q ⊆ nudge c.y.hall q
  tag : Separate c X Y q
  test {τ} : τ ∈ (reply c X q).test → Lit c Y q q.x τ
  walk {k} : q.high → Step c X k → k.swing → ∀ t ∈ k.span,
    k.trace t ∈ nudge c.y.hall q → Lit c Y q (k.trace t) (k.velocity t)

/-- Claims for slopes through a contact. -/
structure Charge (c : Coupon) (X Y : Token) : Prop where
  pair : PairTest c X Y
  glint {q} : q.high → Due c q X → Due c q Y → Glint c q X Y

namespace Signal

-- Pair arguments in common background hypotheses (as for the
-- slope tests themselves); only some of these are needed by
-- particular steps on the way.

set_option linter.unusedSectionVars false
variable [Factory] [AddressBook] [Starlight] [Recipe] [Guidebook]
variable [GenericTheory] [ArcTheory] [AxK.Theory]
variable {f : Aiming} {c : Coupon} (g : Signal f c)
include g
variable {w v : Copy} {X Y : Token} {q : Query} {x : Pin} {τ : K4}

theorem deliver (hn : X.role ≠ .pole) (ha : Ahead c X Y)
    (works : ∀ ⦃q⦄, Due c q X → Due c q Y → StepsIn c X Y q) :
    Charge c X Y := by
  refine ⟨⟨?_, ha, fun h => (hn h).elim⟩, ?_⟩
  · intro q a b
    have w := works a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d _ _ _ t h
      exact (paid_pos (w.test t (.inl rfl) (minute_self g.light _) d _ h)).1
    · intro d _ _ _ _ t h
      exact (paid_pos (w.test t (.inl rfl) (minute_self g.light _) d _ h)).2
    · intro d _ _ _ _ t h y
      exact g.bite_margin.trans (w.test t (w.reach y) y.2 d _ h)
    · exact fun {pan} h => w.tag h pan
  · intro q h a b k hk s t ht hx d
    have v := (works a b).walk h hk s t ht hx
    exact paid_pos (v hx (minute_self g.light _) d 0 (by constructor <;> norm_num))

theorem motion
    {k} (hk : Step c w.token k) {t} (ht : t ∈ k.span) :
    k.velocity t ∈ test c w (k.trace t) := by
  obtain ⟨r, j⟩ := g.picks.travels hk
  have b : Clear w (-p^5) 1.15 (r.z t) := by
    refine ⟨le_trans ?_ (j.clear ht).1, (j.clear ht).2⟩
    split <;> wks [(g.widths k.day).1]
  exact ⟨k.day, r.south, r.z t, b, j.place ht, r.rate, j.out ht,
    (0, r.rate), by rw [sub_self, size_zero]; wks [], (j.velocity ht).symm⟩

/-- For the direction from a wall we can use the same
slope test for both purposes. -/
theorem goes
    (a : Due c q w.token)
    (s : Separate c w.token Y q)
    (h : ∀ ⦃x τ⦄, x ∈ nudge c.y.hall q → τ ∈ test c w x → Lit c Y q x τ) :
    StepsIn c w.token Y q where
  reach := fun _ => g.box_in a
  tag := s
  test := by rw [g.picks.test]; exact h (.inl rfl)
  walk := fun _ hk _ _ ht hx => h hx (g.motion hk ht)

/-! ### Wall-wall -/

theorem wall_charge (ne : w ≠ v) : Charge c w.token v.token := by
  refine g.deliver (by intro h; cases h) (ahead_of_le_rank le_rfl) ?_
  intro q a b
  refine g.goes a ?_ ?_
  · -- can't actually see both on top
    intro _ pan h
    rw [g.picks.tag] at h
    split at h
    next t =>
      exact False.elim (ne (((g.spot a).top t).1.trans ((g.spot b).top t).1.symm))
    cases h
  · intro x τ hx t
    obtain ⟨d, h⟩ := t
    obtain ⟨_, _, l⟩ := g.pose b d hx
    obtain ⟨len, u⟩ := (g.meter d).crossing ne (g.close a hx d) l h
    rw [g.hall] at len
    intro y hy m d' α _
    exact g.send b hx len (le_trans (by wks []) u) hy m d' α

/-! ### Distant pairs -/

theorem region_of_site {e z}
    (h : Site c.y.hall w e z x.2) : Role.wall.region c.y.hall x.2 :=
  ⟨not_le.mpr (by wks g.light [h.level]), by wks [h.white.1]⟩

theorem region_due (o : Due c q w.token) :
    Role.wall.region c.y.hall q.x.2 := by
  obtain ⟨_, _, l⟩ := g.center o false
  exact g.region_of_site (x := q.x) (g.site l.in_sight.band l.place)

theorem region_move {k} (hk : Step c w.token k) {t} (ht : t ∈ k.span) :
    Role.wall.region c.y.hall (k.trace t).2 := by
  obtain ⟨_, _, _, z, h, _⟩ := g.motion hk ht
  exact g.region_of_site (x := k.trace t) (g.site (z.sight le_rfl).band h)

theorem distant
    (e : Y.role = .rim ∨ Y.role = .fly ∨ Y.role = .arc)
    (r : Y.rank ≤ w.token.rank) :
    Charge c w.token Y ∧ Charge c Y w.token := by
  have loc : Local c Y.role := by
    rcases e with h|h|h <;> rw [h]
    · exact g.rim
    · exact g.fly
    · exact g.arc
  have apart {x} (k : Role.wall.region c.y.hall x) : ¬ Y.role.region c.y.hall x := by
    rcases e with h|h|h <;> rw [h]
    · exact not_le.mpr (lt_trans (by norm_num) k.2)
    · exact k.1
    · exact fun a => k.2.not_ge a.2
  obtain ⟨p, t⟩ := loc.disjoint rfl
    (by rcases e with h|h|h <;> rw [h] <;> exact nofun)
    (by rcases e with h|h|h <;> rw [h] <;> exact nofun)
    r (fun _ d => apart (g.region_due d))
      (fun _ k _ _ h => apart (g.region_move k h))
  exact ⟨⟨p, fun _ a b => (apart (g.region_due a) (loc.due rfl b)).elim⟩,
    ⟨t, fun _ b a => (apart (g.region_due a) (loc.due rfl b)).elim⟩⟩

/-! ## Crossing with the bridge layers -/

variable (r : Y.role = .bridge ∨ Y.role = .mate)
include r

theorem earlier (v : Y.Valid) : Earns c Y :=
  r.elim (fun e => g.bridge.slot e v) (fun e => g.mate.slot e v)

section
variable (b : Due c q Y)
include b

theorem quartet
    {d e z} (hz : z ∈ Course.sheet p) (hx : Place (c.day d) w e z q.x) :
    Quartet c Y q ∧ Tone q w z := by
  have s := g.site (band_of_sheet hz) hx
  have k := g.music.quartet s.white b r
  exact ⟨k, Tone.of_window s.window k.near⟩

/-- Direction from wall to bridge.

This works even if only the bridge layer is due. A pose at x
suffices. From there we reach the center to apply the split
inequalities, and also any nearby y at which the test is
requested. -/
theorem from_wall
    (hx : x ∈ nudge c.y.hall q) (ht : τ ∈ test c w x) :
    Lit c Y q x τ := by
  obtain ⟨d, e, z, cl, xz, s, o, u, hu, hv⟩ := ht
  have hz := cl.sight le_rfl
  -- Go to center.
  obtain ⟨t, hz', hp, n⟩ := g.slide d hx hz xz (.inl rfl)
  obtain ⟨k, a⟩ := g.quartet r b hz' hp
  have sign := a.rate (n.time.trans (by wks g.light []))
    (by unfold leanRoom; wks (g.kit d).light []) o
  -- Movement described via the center steering.
  have near : (course w z).Within (course w t) (p^80) :=
    let v := n.steer g.light hz.band (band_of_sheet hz') w
    ⟨v.1.trans (by wks g.light []), v.2.trans (by wks g.light [])⟩
  have v := ((g.kit d).runs hz.sheet xz hu o.1.2).amend near o.1.2
  rw [hv, g.hall] at v
  -- Evaluation at y, which is very close.
  intro y hy m
  obtain ⟨_, hzy, hpy, _⟩ := g.slide d hx hz xz hy
  have f := a.outgoing sign o.1.1 (v.move g.light
    ((g.kit d).safe hz.sheet xz) ((g.kit d).safe hzy hpy) m o.1.2)
  intro d' α h
  exact le_trans (by wks []) (k.sings a.groove y hy τ f d' α h)

variable (a : Due c q w.token)
include a

theorem separate : Separate c w.token Y q := by
  intro h pan p
  -- Both tagged would require a top reply from the wall.
  rw [g.picks.tag] at p
  split at p
  case isFalse => cases p
  case isTrue t =>
    cases p
    obtain ⟨_, _, l⟩ := g.center a false
    obtain ⟨k, v⟩ := g.quartet r b l.sheet l.place
    have hm := (k.choir v.groove a.rank).1
    -- Mate answers for the upper panel, not wide.
    rw [(((g.earlier r b.valid).high b h).top t).2, hm]
    exact nofun

/-- Direction to wall from bridge contact (necessarily mate).
Use the center pose for measuring; y may differ (a little)
from the location x giving the tangent vector. -/
theorem back_wall : StepsIn c Y w.token q := by
  obtain ⟨_, z, l⟩ := g.center a false
  obtain ⟨k, v⟩ := g.quartet r b l.sheet l.place
  obtain ⟨_, test, motion⟩ := k.choir v.groove a.rank
  have come {x τ} (hx : x ∈ nudge c.y.hall q)
      (ch : Chorus c.y.hall q x.2 τ) :
      Lit c w.token q x τ := by
    intro y hy m d α _
    have b := v.incoming l.edge ch
    have lit := g.reading a (.inl rfl) l hx hy m d α
    refine le_trans (by wks []) (lit.gain (U := p^32) g.light (by wks []) ?_)
    unfold length
    wks g.light [b, ch.1.1, ch.1.2]
  exact {
    reach := fun _ => g.box_in a
    tag := fun h pan e e' => g.separate r b a h pan e' e
    test := fun t => come (.inl rfl) (test _ t)
    walk := fun h hk s t ht hx => come hx (motion h _ hk s t ht hx) }

end

theorem ahead : Ahead c w.token Y := by
  intro _ k hk _ j _ t ht b _
  left
  have hx : k.trace t ∈ nudge c.y.hall (qlow j (k.trace t)) := .inl rfl
  have f := g.from_wall r b hx (g.motion hk ht)
  intro α h
  exact div_pos
    (paid_pos (f hx (minute_self g.light _) false α h)).1
    (((g.earlier r b.valid).current b).pos false hx)

theorem bridge_charge (rank : Y.rank ≤ w.token.rank) :
    Charge c w.token Y ∧ Charge c Y w.token := by
  refine ⟨g.deliver (by intro h; cases h) (g.ahead r) ?_,
    g.deliver ?_ (ahead_of_le_rank rank) (fun _ b a => g.back_wall r b a)⟩
  · intro q a b
    exact g.goes a (g.separate r b a) (fun _ _ hx t => g.from_wall r b hx t)
  · rcases r with e|e <;> rw [e] <;> exact nofun

/-! ## Putting the pair tests together -/

omit r

theorem charges (rank : Y.rank ≤ w.token.rank)
    (v : Y.Valid) (ne : w.token ≠ Y) :
    Charge c w.token Y ∧ Charge c Y w.token := by
  cases e : Y.role with
  | rim => exact g.distant (.inl e) rank
  | fly => exact g.distant (.inr (.inl e)) rank
  | arc => exact g.distant (.inr (.inr e)) rank
  | bridge => exact g.bridge_charge (.inl e) rank
  | mate => exact g.bridge_charge (.inr e) rank
  | wall =>
    obtain ⟨u, rfl⟩ := g.cast.tokens e v
    have d : w ≠ u := fun h => ne (congrArg _ h)
    exact ⟨g.wall_charge d, g.wall_charge (Ne.symm d)⟩
  | pole =>
    exfalso
    unfold Token.rank at rank
    rw [e] at rank
    exact (by decide : ¬ (9:ℤ) ≤ 8) rank

/-- For funding. -/
public theorem pair (e : X.role = .wall) (r : Y.rank ≤ X.rank)
    (u : X.Valid) (v : Y.Valid) (ne : X ≠ Y) :
    PairTest c X Y ∧ PairTest c Y X := by
  obtain ⟨w, rfl⟩ := g.cast.tokens e u
  obtain ⟨a, b⟩ := g.charges r v ne
  exact ⟨a.pair, b.pair⟩

public theorem glint (h : q.high) (a : Due c q w.token) (b : Due c q Y)
    (ne : w.token ≠ Y) (r : Y.rank ∈ Icc 6 8) :
    Glint c q w.token Y ∧ Glint c q Y w.token := by
  obtain ⟨u, v⟩ := g.charges r.2 b.valid ne
  exact ⟨u.glint h a b, v.glint h b a⟩

end Signal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
