module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Merlin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.RFast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseRGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox

/-!
# A secant theorem on the meridian map

For geometry of the wall pair we first analyze the leading meridian
map. A positive Jacobian estimate does a lot of work here, and even
has a secant version. In particular we can throw two arbitrary points
at the secant estimate: they needn't even be associated to the same
wedge. This is the foundation of our comparison arguments near
competing faces.

We start with elementary trigonometry in K and some useful estimates in
clouds. After proving the secant theorem we put it to use: the single
wall wedge, through inverse Lipschitz, local coverage and dual estimates
(the Jacobian later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Cloud.RFast KArith

open Ultra ZoomCalc
open ZoomCalc.Cloud ZoomCalc.Cart
open Wall Wall.Course
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

open Wall.Ops (sh ch)

/-! ## Trigonometry -/
section
open scoped TrigBox
variable [Zoom]

def cardinal (f : K → K) (x : K) :=
  if x = 0 then 1 else f x / x

def sc (x : K) := cardinal K.sin x
def hc (x : K) := cardinal sh x

theorem ch_eq (x : K) : ch x = (x.exp + (-x).exp)/2 := rfl
theorem sh_eq (x : K) : sh x = (x.exp - (-x).exp)/2 := rfl
theorem ch_zero : ch (0 : K) = 1 := by rw [ch_eq, neg_zero, K.exp_zero]; karith
theorem sh_zero : sh (0 : K) = 0 := by rw [sh_eq, neg_zero]; karith
theorem ch_neg (x : K) : ch (-x) = ch x := by rw [ch_eq, ch_eq, neg_neg]; karith
theorem sh_neg (x : K) : sh (-x) = -sh x := by rw [sh_eq, sh_eq, neg_neg]; karith

theorem sc_zero : sc (0 : K) = 1 := ite_eq_left rfl
theorem hc_zero : hc (0 : K) = 1 := ite_eq_left rfl

theorem sin_eq (x : K) : x.sin = sc x * x := by
  unfold sc cardinal
  split
  · subst x; simp
  · exact (div_mul_cancel₀ _ ‹_›).symm

theorem sh_mul (x : K) : sh x = hc x * x := by
  unfold hc cardinal
  split
  · subst x; simp [sh_zero]
  · exact (div_mul_cancel₀ _ ‹_›).symm

private theorem plus_half (x y : K) : (x+y)/2 + (y-x)/2 = y := by karith
private theorem minus_half (x y : K) : (x+y)/2 + -((y-x)/2) = x := by karith

theorem sin_diff (x y : K) :
    y.sin - x.sin = K.cos ((x+y)/2) * sc ((y-x)/2) * (y-x) := by
  conv_lhs => lhs; rw [← plus_half x y, K.sin_add]
  conv_lhs => rhs; rw [← minus_half x y, K.sin_add, K.sin_neg, K.cos_neg]
  rw [sin_eq ((y-x)/2)]
  karith

theorem cos_diff (x y : K) :
    y.cos - x.cos = -(K.sin ((x+y)/2) * sc ((y-x)/2) * (y-x)) := by
  conv_lhs => lhs; rw [← plus_half x y, K.cos_add]
  conv_lhs => rhs; rw [← minus_half x y, K.cos_add, K.sin_neg, K.cos_neg]
  rw [sin_eq ((y-x)/2)]
  karith

/-- Angular travel regime used for all secant estimates. -/
abbrev Time (x : K) := |x| ≤ 1.18

theorem time_zero : Time (0 : K) := by unfold Time; norm_num

variable {x y : K}

theorem Time.neg (h : Time x) : Time (-x) := by rwa [Time, abs_neg]

theorem Time.ok (h : Time x) : ExpOK x := by
  apply (ExpOK.real 2).of_le
  rw [map_ofNat]
  karith [(abs_le.mp h).2]

theorem Time.half_sum (hx : Time x) (hy : Time y) : Time ((x+y)/2) := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by karith [a,c], by karith [b,d]⟩

theorem Time.half_diff (hx : Time x) (hy : Time y) : Time ((y-x)/2) := by
  rw [sub_eq_add_neg]
  exact hy.half_sum hx.neg

theorem Time.half (hx : Time x) : Time (x/2) := by
  simpa using hx.half_sum time_zero

private theorem sh_add (hx : Time x) (hy : Time y) :
    sh (x+y) = sh x * ch y + ch x * sh y := by
  simp only [sh_eq, ch_eq, neg_add, K.exp_add hx.ok hy.ok, K.exp_add hx.neg.ok hy.neg.ok]
  karith

private theorem ch_add (hx : Time x) (hy : Time y) :
    ch (x+y) = sh x * sh y + ch x * ch y := by
  simp only [sh_eq, ch_eq, neg_add, K.exp_add hx.ok hy.ok, K.exp_add hx.neg.ok hy.neg.ok]
  karith

theorem sh_diff (hx : Time x) (hy : Time y) :
    sh y - sh x = ch ((x+y)/2) * hc ((y-x)/2) * (y-x) := by
  have m := hx.half_sum hy
  have d := hx.half_diff hy
  conv_lhs => lhs; rw [← plus_half x y, sh_add m d]
  conv_lhs => rhs; rw [← minus_half x y, sh_add m d.neg, sh_neg, ch_neg]
  rw [sh_mul ((y-x)/2)]
  karith

theorem ch_diff (hx : Time x) (hy : Time y) :
    ch y - ch x = sh ((x+y)/2) * hc ((y-x)/2) * (y-x) := by
  have m := hx.half_sum hy
  have d := hx.half_diff hy
  conv_lhs => lhs; rw [← plus_half x y, ch_add m d]
  conv_lhs => rhs; rw [← minus_half x y, ch_add m d.neg, sh_neg, ch_neg]
  rw [sh_mul ((y-x)/2)]
  karith

theorem one_cos (x : K) : 1 - x.cos = sc (x/2)^2 * x^2 / 2 := by
  have h := cos_diff 0 x
  rw [K.cos_zero, zero_add, sub_zero, sin_eq (x/2)] at h
  karith [h]

theorem ch_one (hx : Time x) : ch x - 1 = hc (x/2)^2 * x^2 / 2 := by
  have h := ch_diff time_zero hx
  rw [ch_zero, zero_add, sub_zero, sh_mul (x/2)] at h
  karith [h]

omit [Zoom] in
private theorem interval {x y : ℝ} (h : |x| < y) : x ∈ Set.Icc (-y) y := abs_le.mp h.le

theorem cos_low (hx : Time x) : 0.38 ≤ x.cos := by
  apply (decimal_read ..).le (Reads.rep x).cos
  have h : |x| < 1.1801 := by unfold Time at hx; karith [hx]
  filter_upwards [(Reads.rep x).abs.ev_lt (decimal_read ..) h] with i hi
  trigbox [interval hi]

theorem cos_sheet (hx : |x| ≤ 1.159) : 0.399 ≤ x.cos := by
  apply (decimal_read ..).le (Reads.rep x).cos
  have h : |x| < 1.1591 := by karith [hx]
  filter_upwards [(Reads.rep x).abs.ev_lt (decimal_read ..) h] with i hi
  trigbox [interval hi]

theorem ch_high (hx : Time x) : ch x ≤ 1.8 := by
  apply (ch_read (Reads.rep x) hx.ok hx.neg.ok).le (decimal_read ..)
  have h : |x| < 1.1801 := by unfold Time at hx; karith [hx]
  filter_upwards [(Reads.rep x).abs.ev_lt (decimal_read ..) h] with i hi
  change Real.cosh _ ≤ _
  trigbox [interval hi]

theorem ch_low (hx : Time x) : 1 ≤ ch x := by
  rw [← sub_nonneg, ch_one hx]
  positivity

theorem sh_lifts {A R : Type} [Reps A R] {f : A → K} {s : Set A}
    (h : LiftsOn f s) (t : ∀ a ∈ s, Time (f a)) :
    LiftsOn (fun a => sh (f a)) s := by
  simp only [sh_eq]
  exact ((h.exp (fun a ha => (t a ha).ok)).sub
    (h.neg.exp (fun a ha => (t a ha).neg.ok))).div (.const _) (fun _ _ => by norm_num)

theorem ch_lifts {A R : Type} [Reps A R] {f : A → K} {s : Set A}
    (h : LiftsOn f s) (t : ∀ a ∈ s, Time (f a)) :
    LiftsOn (fun a => ch (f a)) s := by
  simp only [ch_eq]
  exact ((h.exp (fun a ha => (t a ha).ok)).add
    (h.neg.exp (fun a ha => (t a ha).neg.ok))).div (.const _) (fun _ _ => by norm_num)

variable [IntegrationTheory]

private theorem mean (f g : K → K) (a : f 0 = 0) (b : g 0 = 1)
    (l : LiftsOn f {z | Time z}) (d : ∀ z, Time z → HasDifZ f z 1 (g z))
    (hx : Time x) : ∃ z, |z| ≤ |x| ∧ cardinal f x = g z := by
  rcases lt_trichotomy 0 x with h|h|h
  · have i : ∀ z ∈ Set.Icc 0 x, |z| ≤ |x| :=
      fun _ w => by simpa [abs_of_nonneg w.1, abs_of_pos h] using w.2
    have s := fun z hz => (i z hz).trans hx
    obtain ⟨z,hz,k⟩ := mean_valueZ h (l.mono s) (fun z w => d z (s z (Set.Ioo_subset_Icc_self w)))
    refine ⟨z, i z (Set.Ioo_subset_Icc_self hz), ?_⟩
    rw [cardinal, ite_eq_right h.ne', div_eq_iff h.ne']
    karith [k, a]
  · subst x; exact ⟨0, le_rfl, by simp [cardinal, b]⟩
  · have i : ∀ z ∈ Set.Icc x 0, |z| ≤ |x| :=
      fun _ w => by simpa [abs_of_nonpos w.2, abs_of_neg h] using w.1
    have s := fun z hz => (i z hz).trans hx
    obtain ⟨z,hz,k⟩ := mean_valueZ h (l.mono s) (fun z w => d z (s z (Set.Ioo_subset_Icc_self w)))
    refine ⟨z, i z (Set.Ioo_subset_Icc_self hz), ?_⟩
    rw [cardinal, ite_eq_right h.ne, div_eq_iff h.ne]
    karith [k, a]

variable [ElemTheory]

theorem sc_mean (hx : Time x) :
    ∃ z : K, |z| ≤ |x| ∧ sc x = z.cos :=
  mean _ _ K.sin_zero K.cos_zero (LiftsOn.id.sin)
    (fun z _ => by simpa using hasDifZ_sin z 1) hx

theorem hc_mean (hx : Time x) :
    ∃ z : K, |z| ≤ |x| ∧ hc x = ch z :=
  mean _ _ sh_zero ch_zero (sh_lifts .id (fun _ e => e))
    (fun z h => by
      simpa using dif_sh (HasDifZ.id (x := z) (v := 1)) h.ok h.neg.ok) hx

theorem sc_range (hx : Time x) : 0.38 ≤ sc x ∧ sc x ≤ 1 := by
  obtain ⟨z,t,e⟩ := sc_mean hx
  rw [e]
  exact ⟨cos_low (t.trans hx), (le_abs_self _).trans z.abs_cos_le_one⟩

theorem hc_range (hx : Time x) : 1 ≤ hc x ∧ hc x ≤ 1.8 := by
  obtain ⟨z,t,e⟩ := hc_mean hx
  rw [e]
  exact ⟨ch_low (t.trans hx), ch_high (t.trans hx)⟩

theorem cos_decrease {z w : K} (nz : 0 ≤ z) (h : z < w) (tw : Time w) :
    w.cos < z.cos := by
  have tz : Time z := by
    unfold Time; rw [abs_of_nonneg nz]
    exact h.le.trans ((le_abs_self _).trans tw)
  rw [← sub_neg, cos_diff, sin_eq, neg_lt_zero]
  have pos {x} (t : Time x) : 0 < sc (x : K) := by karith [(sc_range t).1]
  exact mul_pos (mul_pos
    (mul_pos (pos (tz.half_sum tw)) (by karith [nz, h]))
    (pos (tz.half_diff tw))) (sub_pos.mpr h)

end

/-! ## Trigonometric estimates in clouds -/

section
variable [Overcast]

/-- Comparable with sign agreement (even if zero). -/
abbrev Faces (x y : HK) : Prop := x ≐ᶜ y ∧ Fell (0 ≤ x*y)

scoped infix:50 " ≃ₛ " => Faces

abbrev Moment (x : HK) := Fell (Time x)

variable {x y : HK}

theorem moment (sx : x ≺ᶜ 1) : Moment x := by
  unfold Moment Time; rfast [sx]

namespace Moment

theorem half (hx : Moment x) : Moment (x/2) :=
  Fell.mono hx Time.half

theorem sum (hx : Moment x) (hy : Moment y) : Moment ((x+y)/2) :=
  (Fell.and hx hy).mono fun h => h.1.half_sum h.2

theorem diff (hx : Moment x) (hy : Moment y) : Moment ((y-x)/2) :=
  (Fell.and hx hy).mono fun h => h.1.half_diff h.2

theorem bd (hx : Moment x) : x ≲ᶜ 1 := by rfast [hx]

theorem cos (hx : Moment x) : x.cos ≃ₛ 1 := by
  have l : Fell (0.38 ≤ x.cos) := Fell.mono hx cos_low
  have h : Fell (|x.cos| ≤ 1) := .of_forall x.abs_cos_le_one
  rfast [l, h]

theorem cosh (hx : Moment x) : ch x ≃ₛ 1 := by
  have l : Fell (1 ≤ ch x) := Fell.mono hx ch_low
  have h : Fell (ch x ≤ 1.8) := Fell.mono hx ch_high
  rfast [l, h]

variable [IntegrationTheory] [ElemTheory]

theorem sinc (hx : Moment x) : sc x ≃ₛ 1 := by
  have b : Fell (0.38 ≤ sc x ∧ sc x ≤ 1) := Fell.mono hx sc_range
  rfast [b]

theorem sinhc (hx : Moment x) : hc x ≃ₛ 1 := by
  have b : Fell (1 ≤ hc x ∧ hc x ≤ 1.8) := Fell.mono hx hc_range
  rfast [b]

theorem sin (hx : Moment x) : x.sin ≃ₛ x := by
  rfast [Fell.of_forall (sin_eq x), hx.sinc]

theorem sinh (hx : Moment x) : sh x ≃ₛ x := by
  rfast [Fell.of_forall (sh_mul x), hx.sinhc]

theorem one_cos (hx : Moment x) : 1 - x.cos ≃ₛ x^2 := by
  rfast [Fell.of_forall (Merlin.one_cos x), hx.half.sinc]

theorem ch_one (hx : Moment x) : ch x - 1 ≃ₛ x^2 := by
  rfast [Fell.mono hx Merlin.ch_one, hx.half.sinhc]

theorem sin_diff (hx : Moment x) (hy : Moment y) :
    y.sin - x.sin ≃ₛ y-x := by
  rfast [Fell.of_forall (Merlin.sin_diff x y), (hx.sum hy).cos, (hx.diff hy).sinc]

theorem cos_diff (hx : Moment x) (hy : Moment y) :
    y.cos - x.cos ≃ₛ -((x+y)*(y-x)) := by
  rfast [Fell.of_forall (Merlin.cos_diff x y), (hx.sum hy).sin, (hx.diff hy).sinc]

theorem sh_diff (hx : Moment x) (hy : Moment y) :
    sh y - sh x ≃ₛ y-x := by
  rfast [(Fell.and hx hy).mono (fun h => Merlin.sh_diff h.1 h.2),
    (hx.sum hy).cosh, (hx.diff hy).sinhc]

theorem ch_diff (hx : Moment x) (hy : Moment y) :
    ch y - ch x ≃ₛ (x+y)*(y-x) := by
  rfast [(Fell.and hx hy).mono (fun h => Merlin.ch_diff h.1 h.2),
    (hx.sum hy).sinh, (hx.diff hy).sinhc]

theorem sinc_close (hx : Moment x) : sc x - 1 ≲ᶜ x^2 := by
  obtain ⟨z,h⟩ := fell_exists.mp (Fell.mono hx sc_mean)
  have tz : Moment z := (Fell.and hx h).mono fun hh => hh.2.1.trans hh.1
  rfast [h.left, h.mono (fun t => congrArg (· - 1) t.2), tz.one_cos]

theorem sinhc_close (hx : Moment x) : hc x - 1 ≲ᶜ x^2 := by
  obtain ⟨z,h⟩ := fell_exists.mp (Fell.mono hx hc_mean)
  have tz : Moment z := (Fell.and hx h).mono fun hh => hh.2.1.trans hh.1
  rfast [h.left, h.mono (fun t => congrArg (· - 1) t.2), tz.ch_one]

theorem sin_close (hx : Moment x) : x.sin - x ≲ᶜ x^3 := by
  have e : Fell (x.sin - x = (sc x - 1) * x) :=
    .of_forall (by intro; rw [sin_eq, sub_mul, one_mul])
  rfast [e, hx.sinc_close]

theorem sh_close (hx : Moment x) : sh x - x ≲ᶜ x^3 := by
  have e : Fell (sh x - x = (hc x - 1) * x) :=
    .of_forall (by intro; rw [sh_mul, sub_mul, one_mul])
  rfast [e, hx.sinhc_close]

end Moment
end

/-! ## Rectangular secant -/

section
variable [Zoom]

/-- Vertical height measured from the pole. -/
def dropZ (a t : K) := 1 - a.cos * t.cos

structure Box where
  A : K
  B : K
  C : K
  D : K

namespace Box

def det (m : Box) := m.A * m.D - m.B * m.C

abbrev Maps (m : Box) (x y z r : K) :=
  z = m.A*x + m.B*y ∧ r = m.C*x + m.D*y

variable {m : Box} {x y z r : K}

theorem Maps.first (h : m.Maps x y z r) : m.det * x = m.D*z - m.B*r := by
  rw [h.1, h.2, det]; karith

theorem Maps.second (h : m.Maps x y z r) : m.det * y = -m.C*z + m.A*r := by
  rw [h.1, h.2, det]; karith

def tangent (p : K) (w : Copy) (a t : K) : Box where
  A := a.sin * t.cos
  B := a.cos * t.sin
  C := slope p w a t
  D := radialDot p w a t

theorem det_tangent (p : K) (w : Copy) (a t : K) :
    (tangent p w a t).det = meridianDet p w a t := rfl

def Secant (m : Box) (p : K) (w : Copy) (a t b u : K) : Prop :=
  m.Maps (b-a) (u-t) (dropZ b u - dropZ a t) (radial p w b u - radial p w a t)

theorem Secant.reverse {p : K} {w : Copy} {a t b u : K} (h : m.Secant p w a t b u) :
    m.Secant p w b u a t := by
  constructor
  · karith [h.1]
  · karith [h.2]

/-- Exact secant matrix taking the aperture step first, then the angular
time step. -/
def stride (p : K) (w : Copy) (a t b u : K) : Box where
  A := t.cos * K.sin ((a+b)/2) * sc ((b-a)/2)
  B := b.cos * K.sin ((t+u)/2) * sc ((u-t)/2)
  C := w.sign * K.cos ((a+b)/2) * sc ((b-a)/2) * (1-ch t) - sh t / p.sqrt
  D := radialDot p w b ((t+u)/2) * hc ((u-t)/2)

theorem stride_diag (p : K) (w : Copy) (a t : K) :
    stride p w a t a t = tangent p w a t := by
  have e (x : K) : (x+x)/2 = x := by karith
  simp only [stride, tangent, sub_self, zero_div, sc_zero, hc_zero, e, mul_one]
  rw [mul_comm t.cos]
  rfl

theorem stride_secant (p : K) (w : Copy) (a t b u : K) (ht : Time t) (hu : Time u) :
    (stride p w a t b u).Secant p w a t b u := by
  constructor
  · simp only [dropZ, stride]
    karith [cos_diff a b * t.cos, cos_diff t u * b.cos]
  let m := stride p w a t b u
  suffices h : radial p w b t - radial p w a t = m.C * (b-a) by
    have g : radial p w b u - radial p w b t = m.D * (u-t) := by
      simp only [radial, m, stride, radialDot]
      karith [sh_diff ht hu * vel p b, ch_diff ht hu * (tip p w - center w b)]
    change _ = m.C * _ + m.D * _
    karith [h, g]
  simp only [radial, center, vel, m, stride]
  karith [sin_diff a b * (w.sign * (1-ch t))]

end Box
end

/-! ## Scales and the radial map -/

section
variable [Overcast]

abbrev HB : Type := [Drop] → Box

/-- Small positive width. -/
abbrev Width (p : HK) := Fell (0 < p) ∧ p ≺ᶜ 1

/-- Aperture regime and angular time regime for secant estimates.
We only care that the aperture is of order `p`. -/
structure Strip (p a t : HK) : Prop where
  width : Width p
  aperture : a ≃ₛ p
  t : Moment t

variable {p a t : HK}

theorem Width.sq (hp : Width p) : p.sqrt ^ 2 ≃ₛ p := by rfast [hp]

theorem Strip.small (s : Strip p a t) : a ≺ᶜ 1 := by rfast [s.width, s.aperture]
theorem Strip.mo (s : Strip p a t) : Moment a := moment s.small

variable (w : [Drop] → Copy)

theorem sign_same : w.sign ≐ᶜ 1 := by
  rfast [Fell.of_forall (w.sign_sq (A := K))]

theorem tip_close : tip p w - 0.116 ≲ᶜ p^10 := by
  have e : Fell (tip p w - 0.116 = 0 ∨ tip p w - 0.116 = -(p^10)) := .of_forall (by
    intro
    unfold tip
    split
    · right; karith
    · left; karith)
  rfast [e]

theorem Width.tip_mag (hp : Width p) : tip p w ≃ₛ 1 := by
  rfast [tip_close (p := p) w, hp]

namespace Strip

theorem vel_close (s : Strip p a t) : vel p a - 0.0001 ≲ᶜ p.sqrt := by
  have e : Fell (vel p a - 0.0001 = -(a/p.sqrt)) := .of_forall (by intro; unfold vel; karith)
  rfast [e, s.width, s.aperture]

theorem vel_mag (s : Strip p a t) : vel p a ≃ₛ 1 := by rfast [s.vel_close, s.width]

variable [IntegrationTheory] [ElemTheory]

theorem opening (s : Strip p a t) : a.sin ≃ₛ p := by rfast [s.mo.sin, s.aperture]

theorem center_mag (s : Strip p a t) : center w a ≐ᶜ p := by
  change w.sign * a.sin ≐ᶜ p
  rfast [sign_same w, s.opening]

theorem radial_bd (s : Strip p a t) : radial p w a t ≲ᶜ 1 := by
  unfold radial
  rfast [s.center_mag w, s.width.tip_mag w, s.vel_mag, s.t.cosh, s.t.sinh, s.t.bd, s.width]

theorem dot_bd (s : Strip p a t) : radialDot p w a t ≲ᶜ 1 := by
  unfold radialDot
  rfast [s.center_mag w, s.width.tip_mag w, s.vel_mag, s.t.cosh, s.t.sinh, s.t.bd, s.width]

theorem dot_mag (s : Strip p a t) (h : t ≺ᶜ 1) : radialDot p w a t ≃ₛ 1 := by
  unfold radialDot
  rfast [s.center_mag w, s.width.tip_mag w, s.vel_mag, s.t.cosh, s.t.sinh, h, s.width]

theorem slope_mag (s : Strip p a t) : slope p w a t ≃ₛ -(t/p.sqrt) := by
  change w.sign * a.cos * (1-ch t) - sh t / p.sqrt ≃ₛ -(t/p.sqrt)
  rfast [sign_same w, s.mo.cos, s.t.ch_one, s.t.sinh, s.t.bd, s.width]

end Strip
end

/-! ## Secant determinant

The main trick: use a different rectangle according to which travel
time is larger in absolute value. This makes the off-diagonal
contribution `-B*C` nonnegative. The diagonal one `A*D` is positive
of order `p` or, if the travel times aren't small and don't nearly
cancel, just bounded by that (the off-diagonal then dominates).
-/

section
variable [Overcast]

/-- Estimates for the meridian secant matrix. -/
structure Regular (p t u : HK) (m : HB) : Prop where
  a : m.A ≃ₛ p
  b : m.B ≃ₛ t + u
  c : m.C ≲ᶜ 1 / p.sqrt
  d : m.D ≲ᶜ 1
  det : m.det ≃ₛ p + (|t+u| * (|t| + |u|)) / p.sqrt

variable {p t u : HK} {m : HB}

theorem Regular.rev (h : Regular p t u m) : Regular p u t m :=
  ⟨h.a, by rfast [h.b], h.c, h.d, by rfast [h.det]⟩

theorem Regular.lower (h : Regular p t u m) (hp : Width p) :
    Fell (0 < m.det) ∧ p ≲ᶜ m.det := by rfast [h.det, hp]

theorem Regular.upper (h : Regular p t u m) (hp : Width p) (ht : Moment t) (hu : Moment u) :
    m.det ≲ᶜ 1 / p.sqrt := by rfast [h.det, hp, ht.bd, hu.bd]

private theorem determinant (hp : Width p) (ht : Moment t) (far : Fell (|u| ≤ |t|))
    (a : m.A ≃ₛ p) (b : m.B ≃ₛ t+u)
    (c : m.C ≃ₛ -(t / p.sqrt))
    (d : m.D ≲ᶜ 1) (e : (t+u)/2 ≺ᶜ 1 → m.D ≃ₛ 1) :
    Regular p t u m := by
  refine ⟨a,b, by rfast [c, ht.bd], d, ?_⟩
  unfold Box.det
  have s : Fell (0 ≤ t * (t+u)) := by
    refine far.mono ?_
    intro _ h
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l] at h
      exact mul_nonneg l (by karith [(abs_le.mp h).1])
    rw [abs_of_nonpos l] at h
    exact mul_nonneg_of_nonpos_of_nonpos l (by karith [(abs_le.mp h).2])
  have off : -(m.B*m.C) ≃ₛ (|t+u| * (|t| + |u|)) / p.sqrt :=
    by rfast [hp, b, c, far, s]
  by_cases h : (t+u)/2 ≺ᶜ 1
  · rfast [hp, a, e h, off]
  rfast [hp, a, d, off, h]

variable [IntegrationTheory] [ElemTheory]
variable {a b : HK}

theorem stride_regular (w : [Drop] → Copy) (s : Strip p a t) (q : Strip p b u)
    (far : Fell (|u| ≤ |t|)) :
    Regular p t u (Box.stride p w a t b u) := by
  have ht := s.t
  have hp := s.width
  have f := s.mo.sum q.mo
  have g := (s.mo.diff q.mo).sinc
  have h := ht.sum q.t
  have i := ht.diff q.t
  have r : Strip p b ((t+u)/2) := ⟨hp, q.aperture, h⟩
  apply determinant hp ht far <;> dsimp only [Box.stride]
  · rfast [ht.cos, f.sin, g, s.aperture, q.aperture]
  · rfast [q.mo.cos, h.sin, i.sinc]
  · rfast [sign_same w, f.cos, g, ht.ch_one, ht.sinh, ht.bd, hp]
  · rfast [r.dot_bd w, i.sinhc]
  · intro sm
    rfast [r.dot_mag w sm, i.sinhc]

/-- Global meridian secant estimate. -/
theorem secant (w : [Drop] → Copy) (s : Strip p a t) (q : Strip p b u) :
    ∃ m : HB, Fell (m.Secant p w a t b u) ∧ Regular p t u m := by
  rcases fell_or.mp (.of_forall (le_total |u| |t|)) with h|h
  · exact ⟨_, (Fell.and s.t q.t).mono
      (fun l => Box.stride_secant p w _ _ _ _ l.1 l.2), stride_regular w s q h⟩
  · exact ⟨_, (Fell.and q.t s.t).mono
      (fun l => (Box.stride_secant p w _ _ _ _ l.1 l.2).reverse), (stride_regular w q s h).rev⟩

theorem Strip.tangent (w : [Drop] → Copy) (s : Strip p a t) :
    Regular p t t (Box.tangent p w a t) := by
  simpa only [Box.stride_diag] using stride_regular w s s (.of_forall le_rfl)

theorem Strip.det (w : [Drop] → Copy) (s : Strip p a t) :
    meridianDet p w a t ≃ₛ (p*p.sqrt + t^2)/p.sqrt := by
  have h := (s.tangent w).det
  simp only [Box.det_tangent] at h
  rfast [h, s.width]

theorem Strip.det_finite (w : [Drop] → Copy) (s : Strip p a t) :
    Fell (meridianDet p w a t ∈ Set.Icc (p^2) (1/p^2)) := by
  simp only [Set.mem_Icc]
  rfast [s.det w, s.t.bd, s.width]

end

/-! ## Size bookkeeping for vector estimates in the sequel -/

namespace Cost

section
variable [Zoom] [GenericTheory]
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem pair (x : A × B) : size x = max (size x.1) (size x.2) := by
  apply le_antisymm
  · refine size_le_iff.mpr ⟨(size_nonneg _).trans (le_max_left ..), ?_⟩
    rintro (i | j)
    · exact (abs_coord_le_size x.1 i).trans (le_max_left ..)
    · exact (abs_coord_le_size x.2 j).trans (le_max_right ..)
  · refine max_le (size_le_iff.mpr ⟨size_nonneg _, fun i => ?_⟩)
      (size_le_iff.mpr ⟨size_nonneg _, fun j => ?_⟩)
    · have h := abs_coord_le_size x (Sum.inl (β := Index B) i)
      exact h
    · have h := abs_coord_le_size x (Sum.inr (α := Index A) j)
      exact h

variable {I : Type} [Finite I]

theorem coords {x : I → K} {r : K} :
    size x ≤ r ↔ 0 ≤ r ∧ ∀ i, |x i| ≤ r := by
  rw [size_le_iff]
  exact and_congr_right' ⟨fun h i => h ⟨i, ()⟩, fun h j => h j.1⟩

theorem get (x : I → K) (i : I) : |x i| ≤ size x :=
  (coords.mp le_rfl).2 i

theorem vec (x : Vec K) : size x = max |x 0| (max |x 1| |x 2|) := by
  refine le_antisymm ?_ (max_le (get ..) (max_le (get ..) (get ..)))
  refine coords.mpr ⟨(abs_nonneg _).trans (le_max_left ..), fun i => ?_⟩
  fin_cases i
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

theorem par (x : Param K) : size x =
    max (max |x.1 0| (max |x.1 1| |x.1 2|)) |x.2| := by
  rw [pair, vec, size_k]

theorem state (x : State K) : size x =
    max |x.1| (max (size x.2.1) |x.2.2|) := by
  rw [pair, pair, size_k, size_k]

theorem state_sub (x y : State K) :
    size (x-y) = max |x.1-y.1| (max (size (x.2.1-y.2.1)) |x.2.2-y.2.2|) :=
  state _

theorem par_le {x : Param K} {r} : size x ≤ r ↔
    (|x.1 0| ≤ r ∧ |x.1 1| ≤ r ∧ |x.1 2| ≤ r) ∧ |x.2| ≤ r := by
  simp only [par, max_le_iff]

theorem state_le {x : State K} {r} : size x ≤ r ↔
    |x.1| ≤ r ∧ size x.2.1 ≤ r ∧ |x.2.2| ≤ r := by
  simp only [state, max_le_iff]
end

end Cost

section
variable [Overcast]

abbrev HV := [Drop] → Vec K
abbrev HP := [Drop] → Param K
abbrev HS := [Drop] → State K
abbrev Sheet := [Drop] → Course K
abbrev Wing := [Drop] → Copy

namespace Cost

variable [GenericTheory] {r : HK}

omit [GenericTheory] in
theorem max_abs {x y : HK} :
    max |x| |y| ≲ᶜ r ↔ x ≲ᶜ r ∧ y ≲ᶜ r :=
  ⟨fun h => by rfast [h], fun h => by rfast [h]⟩

theorem vec_iff {x : HV} :
    size x ≲ᶜ r ↔ x 0 ≲ᶜ r ∧ x 1 ≲ᶜ r ∧ x 2 ≲ᶜ r := by
  simp only [vec]
  exact ⟨fun h => by rfast [h], fun h => by rfast [h]⟩

theorem par_iff {x : HP} :
    size x ≲ᶜ r ↔ x.1 0 ≲ᶜ r ∧ x.1 1 ≲ᶜ r ∧ x.1 2 ≲ᶜ r ∧ x.2 ≲ᶜ r := by
  simp only [par]
  exact ⟨fun h => by rfast [h], fun h => by rfast [h]⟩

theorem state_iff {x : HS} :
    size x ≲ᶜ r ↔ x.1 ≲ᶜ r ∧ size x.2.1 ≲ᶜ r ∧ x.2.2 ≲ᶜ r := by
  simp only [state]
  have n : Fell (0 ≤ size x.2.1) := .of_forall (size_nonneg _)
  exact ⟨fun h => by rfast [n, h], fun h => by rfast [n, h]⟩

theorem par_parts (x : HP) :
    x.1 0 ≲ᶜ size x ∧ x.1 1 ≲ᶜ size x ∧ x.1 2 ≲ᶜ size x ∧ x.2 ≲ᶜ size x :=
  par_iff.mp (CBound.refl _)

theorem state_parts (x : HS) :
    x.1 ≲ᶜ size x ∧ size x.2.1 ≲ᶜ size x ∧ x.2.2 ≲ᶜ size x :=
  state_iff.mp (CBound.refl _)

theorem vec_parts (x : HV) :
    x 0 ≲ᶜ size x ∧ x 1 ≲ᶜ size x ∧ x 2 ≲ᶜ size x :=
  vec_iff.mp (CBound.refl _)

theorem par_diff {x y : HP} :
    size (x-y) ≲ᶜ r ↔ x.1 0 - y.1 0 ≲ᶜ r ∧ x.1 1 - y.1 1 ≲ᶜ r ∧
      x.1 2 - y.1 2 ≲ᶜ r ∧ x.2 - y.2 ≲ᶜ r := par_iff

theorem state_diff {x y : HS} :
    size (x-y) ≲ᶜ r ↔ x.1 - y.1 ≲ᶜ r ∧ size (x.2.1 - y.2.1) ≲ᶜ r ∧ x.2.2 - y.2.2 ≲ᶜ r :=
  state_iff

theorem vec_diff {x y : HV} :
    size (x-y) ≲ᶜ r ↔ x 0 - y 0 ≲ᶜ r ∧ x 1 - y 1 ≲ᶜ r ∧ x 2 - y 2 ≲ᶜ r := vec_iff

section
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {x y z : [Drop] → A}

theorem nonneg (x : [Drop] → A) : Fell (0 ≤ size x) := .of_forall (size_nonneg _)

omit [GenericTheory] in
theorem congr (h : Fell (x = y)) (k : size y ≲ᶜ r) : size x ≲ᶜ r := by
  rfast [k, h.mono (fun e => congrArg size e)]

theorem neg (h : size x ≲ᶜ r) : size (-x) ≲ᶜ r := by simpa only [size_neg]

theorem add (h : size x ≲ᶜ r) (k : size y ≲ᶜ r) : size (x+y) ≲ᶜ r := by
  rfast [h, k, Fell.of_forall (size_add_le x y), nonneg (x+y)]

theorem sub (h : size x ≲ᶜ r) (k : size y ≲ᶜ r) : size (x-y) ≲ᶜ r := by
  simpa only [sub_eq_add_neg] using add h (neg k)

theorem sym (h : size (x-y) ≲ᶜ r) : size (y-x) ≲ᶜ r := by
  simpa only [neg_sub] using neg h

theorem approx (h : size (x-y) ≲ᶜ r) (k : size y ≲ᶜ r) : size x ≲ᶜ r := by
  simpa only [sub_add_cancel] using add h k

theorem tri (h : size (x-y) ≲ᶜ r) (k : size (y-z) ≲ᶜ r) : size (x-z) ≲ᶜ r := by
  simpa only [sub_add_sub_cancel] using add h k

theorem scale {t : HK} (h : t * size x ≲ᶜ r) : size (t • x) ≲ᶜ r := by
  simp only [size_smul]
  rfast [h]

end

theorem spin_bd (x : HV) : size (spin x) ≲ᶜ size x := by
  refine vec_iff.mpr ?_
  change -(x 1) ≲ᶜ size x ∧ x 0 ≲ᶜ size x ∧ 0 ≲ᶜ size x
  rfast [vec_parts x]

theorem dot (x y : HV) : x ⬝ᵥ y ≲ᶜ size x * size y := by
  simp only [dotProduct, Fin.sum_univ_three]
  rfast [vec_parts x, vec_parts y]

theorem self (x : HV) : x ⬝ᵥ x ≃ₛ (size x)^2 := by
  simp only [dotProduct, Fin.sum_univ_three, vec]
  rfast []

theorem unit {x : HV} (h : Fell (x ⬝ᵥ x = 1)) : size x ≲ᶜ 1 := by
  rfast [self x, h]

end Cost
end

/-!
# Geometry of a single wall wedge

Given convergence to the leading model, we prove that the actual wedge
map has a good inverse. In this file we focus on the map into state space
(date, direction and rescaled radius), leaving physical coordinates to the
Jacobian argument.

Crucially, we prove inverse Lipschitz **globally**, using the meridian
secant estimate. This gives us both uniqueness (up to the deck shift)
and a way to get quantitative local coverage by a general open mapping
argument. Thus for the coverage questions to come we can get within a
small power of the aperture scale by explicit leading configurations,
then hit the exact target.

The file also develops our estimates through one derivative, including
a dual formula.
-/

/-! ## Pointwise (single-zoom) consequences of readiness -/

section
variable [Zoom]

variable {p d : K} {w : Copy} {c : Course K} {z y : Param K}

theorem band_time (hz : z ∈ band p) : Time z.2 := by
  unfold Time; karith [hz.2]

theorem band_of_sheet (hp : 0 < p) (hz : z ∈ sheet p) : z ∈ band p :=
  ⟨⟨by karith [hp,hz.1.1], by karith [hp,hz.1.2]⟩, by karith [hz.2]⟩

private theorem interp {u v a b t : K} (ht : t ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc u v) (hb : b ∈ Set.Icc u v) :
    a + t*(b-a) ∈ Set.Icc u v :=
  ⟨by karith [ht.2 * ha.1, ht.1 * hb.1], by karith [ht.2 * ha.2, ht.1 * hb.2]⟩

theorem band_line (hz : z ∈ band p) (hy : y ∈ band p) (t : K) (ht : t ∈ Set.Icc 0 1) :
    z + t • (y-z) ∈ band p :=
  ⟨interp ht hz.1 hy.1, abs_le.mpr (interp ht (abs_le.mp hz.2) (abs_le.mp hy.2))⟩

namespace FitChart

theorem hol (h : FitChart p d w c) (hz : z ∈ band p) : HolAt c z := by
  obtain ⟨_, _, _, r⟩ := h
  obtain ⟨k, hk⟩ := r.temper
  exact ⟨k, hk z hz⟩

theorem pos (h : FitChart p d w c) (hz : z ∈ band p) :
    size (c z - orbit p w z) ≤ p^500*d := by
  obtain ⟨_,_,l,r⟩ := h
  exact (r.pos _ hz).trans l.2

theorem norm (h : FitChart p d w c) (hz : z ∈ band p) :
    (c z).2.1 ⬝ᵥ (c z).2.1 = 1 := by
  obtain ⟨_,_,_,r⟩ := h
  exact r.unit _ hz

theorem lifts (h : FitChart p d w c) : LiftsOn c (band p) := by
  obtain ⟨_,_,_,r⟩ := h
  exact r.lifts

theorem orbit_lifts (hp : 0 < p) : LiftsOn (orbit p w) (band p) :=
  ⟨orbit (rep p) w, fun _ hz _ hx =>
    orbit_read (Reads.rep p) hp w hx (band_time hz).ok (band_time hz).neg.ok⟩

variable [ElemTheory] [ArcTheory]

private theorem residual (h : FitChart p d w c) (hz : z ∈ band p) (v : Param K) :
    HasDifZ (fun x => c x - orbit p w x) z v (difZ c z v - orbitVar p w z v) :=
  ((h.hol hz).hasDifZ v).sub
    (dif_orbit p w .id (band_time hz).ok (band_time hz).neg.ok)

variable [GenericTheory]

theorem var (h : FitChart p d w c) (hz : z ∈ band p) (v : Param K) :
    size (difZ c z v - orbitVar p w z v) ≤ size v * (p^500*d) := by
  have nn := size_nonneg v
  obtain ⟨u, hu, he⟩ : ∃ u : Param K, size u ≤ 1 ∧ size v • u = v := by
    rcases nn.eq_or_lt with e|e
    · exact ⟨0, by rw [size_zero]; exact zero_le_one, by
        rw [size_eq_zero.mp e.symm, smul_zero]⟩
    · exact ⟨(size v)⁻¹ • v, by rw [size_smul, abs_inv, abs_of_pos e, inv_mul_cancel₀ e.ne'],
        smul_inv_smul₀ e.ne' _⟩
  have m := (h.residual hz u).dir_smul (size v)
  rw [he] at m
  rw [(h.residual hz v).uniq m, size_smul, abs_of_nonneg nn]
  obtain ⟨_,_,l,r⟩ := h
  exact mul_le_mul_of_nonneg_left ((r.var _ _ hz hu).trans l.2) nn

theorem drift [IntegrationTheory] (h : FitChart p d w c) (hp : 0 < p)
    (hz : z ∈ band p) (hy : y ∈ band p) :
    size ((orbit p w y - orbit p w z) - (c y - c z)) ≤ size (y-z) * (p^500*d) := by
  have n : 0 ≤ p^500*d := by obtain ⟨_,_,l,_⟩ := h; exact l.1.trans l.2
  have e := Opens.segment (h.lifts.sub (orbit_lifts hp (w := w))) (band_line hz hy)
    (mul_nonneg (size_nonneg _) n)
    (fun _ ht => ⟨_, h.residual ht _, h.var ht _⟩)
  rw [← neg_sub (c y - c z), size_neg, sub_sub_sub_comm]
  exact e

end FitChart
end

/-! ## Estimates -/

section
variable [Overcast]

/-- Separation of scales. -/
abbrev Scale (p d : HK) :=
  Width p ∧ Fell (0 < d) ∧ d ≲ᶜ p^500

structure Weave (p d : HK) (w : Wing) (c : Sheet) : Prop where
  scale : Scale p d
  fit : Fell (FitChart p d w c)

structure Visit (p d : HK) (w : Wing) (c : Sheet) (z : HP)
    : Prop extends Weave p d w c where
  band : Fell (z ∈ Wall.band p)

variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}

theorem Weave.visit (h : Weave p d w c) (hz : Fell (z ∈ sheet p)) : Visit p d w c z :=
  ⟨h, (Fell.and h.scale.1.1 hz).mono fun b => band_of_sheet b.1 b.2⟩

namespace Visit

theorem strip (v : Visit p d w c z) : Strip p (z.1 1) z.2 := by
  have a : Fell (0.05*p ≤ z.1 1 ∧ z.1 1 ≤ 1.15*p) := v.band.mono fun h => h.1
  exact ⟨v.scale.1, by rfast [v.scale.1, a], v.band.mono band_time⟩

theorem unit_norm (v : Visit p d w c z) :
    Fell ((c z).2.1 ⬝ᵥ (c z).2.1 = 1) :=
  (v.fit.and v.band).mono fun h => h.1.norm h.2

variable [GenericTheory]

theorem pos (v : Visit p d w c z) :
    size (c z - orbit p w z) ≲ᶜ p^500*d := by
  apply CBound.of_le
  filter_upwards [v.fit,v.band] with i h g
  rw [abs_of_nonneg (size_nonneg _)]
  exact (h.pos g).trans (le_abs_self _)

theorem radial_err (v : Visit p d w c z) :
    (c z).2.2 - radial p w (z.1 1) z.2 ≲ᶜ p^500*d :=
  (Cost.state_diff.mp v.pos).2.2

theorem date_err (v : Visit p d w c z) :
    (c z).1 - (z.1 2 + K.sqrt 27 * z.2) ≲ᶜ p^500*d :=
  (Cost.state_diff.mp v.pos).1

theorem direction (v : Visit p d w c z) :
    size ((c z).2.1 - unit w (z.1 0) (z.1 1) z.2) ≲ᶜ p^500*d :=
  (Cost.state_diff.mp v.pos).2.1

theorem vertical (v : Visit p d w c z) :
    (c z).2.1 2 - (z.1 1).cos * z.2.cos ≲ᶜ p^500*d := by
  have e := (Cost.vec_diff.mp v.direction).2.2
  simp only [unit_last] at e
  exact e

theorem drop (v : Visit p d w c z) :
    dropZ (z.1 1) z.2 - (1 - (c z).2.1 2) ≲ᶜ p^500*d := by
  simpa only [dropZ, sub_sub_sub_cancel_left] using v.vertical

end Visit
end

/-! ## Range buffers -/

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}

/-- Leading radial range; also applies when computing the roof. -/
theorem Strip.radial_range [IntegrationTheory] [ElemTheory] {a t : HK} (s : Strip p a t) (w : Wing) :
    Fell (|radialDot p w a t| ≤ 1 ∧ 0.11 ≤ radial p w a t ∧ radial p w a t ≤ 0.215) := by
  have c0 : Fell (-0.001 ≤ center w a ∧ center w a ≤ 0.001) := by
    rfast [s.center_mag w, s.width]
  have t0 : Fell (-0.001 ≤ tip p w - 0.116 ∧ tip p w - 0.116 ≤ 0.001) := by
    rfast [tip_close (p := p) w, s.width]
  have v0 : Fell (-0.00001 ≤ vel p a - 0.0001 ∧ vel p a - 0.0001 ≤ 0.00001) := by
    rfast [s.vel_close, s.width]
  filter_upwards [c0,t0,v0,s.t] with i c₀ t₀ v₀ h
  have cl := ch_low h
  have cu := ch_high h
  have shb : |Ops.sh t| ≤ 3 := by
    rw [sh_mul, abs_mul, abs_of_nonneg (zero_le_one.trans (hc_range h).1)]
    exact (mul_le_mul (hc_range h).2 h (abs_nonneg _) (by karith)).trans (by karith)
  have vv : 0 ≤ vel p a := by karith [v₀.1]
  have l : 0.114 ≤ tip p w - center w a := by karith [t₀.1, c₀.2]
  have u : tip p w - center w a ≤ 0.118 := by karith [t₀.2, c₀.1]
  have cp : 0 ≤ Ops.ch t := zero_le_one.trans cl
  constructor
  · have p0 : 0 ≤ tip p w - center w a := by karith [l]
    unfold radialDot
    exact abs_le.mpr
      ⟨by karith [(abs_le.mp shb).1*p0, vv*cp, u],
       by karith [(abs_le.mp shb).2*p0, vv*cu, u,v₀.2]⟩
  unfold radial
  exact ⟨by karith [l * cp, cl, (abs_le.mp shb).1 * vv, c₀.1, v₀.2],
    by karith [u * cp, cu, (abs_le.mp shb).2 * vv, c₀.2, v₀.2]⟩

theorem Strip.range [IntegrationTheory] [ElemTheory] {a t : HK} (s : Strip p a t) (w : Wing) :
    Fell (0.11 ≤ radial p w a t ∧ radial p w a t ≤ 0.215) :=
  (s.radial_range w).mono (fun h => h.2)

theorem Visit.date [GenericTheory] (v : Visit p d w c z) :
    Fell (|(c z).1 - z.1 2| ≤ 7) := by
  have s : Fell (|(c z).1 - (z.1 2 + K.sqrt 27 * z.2)| ≤ 0.01) := by
    rfast [v.date_err, v.scale]
  filter_upwards [s, v.band] with i e h
  have r : K.sqrt 27 ≤ 6 := by
    by_contra! g
    karith [g, g * g, K.sq_sqrt (show (0:K) ≤ 27 by karith)]
  obtain ⟨a,b⟩ := abs_le.mp h.2
  have n : 0 ≤ K.sqrt 27 := K.sqrt_nonneg _
  exact abs_le.mpr ⟨by karith [a * n, (abs_le.mp e).1, r],
    by karith [b * n, (abs_le.mp e).2, r]⟩

variable [GenericTheory] [IntegrationTheory] [ElemTheory]

theorem Visit.range (v : Visit p d w c z) :
    Fell ((c z).2.2 ∈ Set.Icc 0.1 0.22) := by
  have s : Fell (|(c z).2.2 - radial p w (z.1 1) z.2| ≤ 0.001) := by
    rfast [v.radial_err, v.scale]
  filter_upwards [s, v.strip.range w] with i e h
  exact ⟨by karith [h.1, (abs_le.mp e).1], by karith [h.2, (abs_le.mp e).2]⟩

theorem Visit.north (v : Visit p d w c z) :
    Fell (0.39 ≤ (c z).2.1 2) := by
  have s : Fell (-0.001 ≤ (c z).2.1 2 - (z.1 1).cos * z.2.cos) := by
    rfast [v.vertical, v.scale]
  have k : Fell (1 - (z.1 1).cos ≤ 0.001) := by
    rfast [v.strip.mo.one_cos, v.strip.small]
  filter_upwards [s,k,v.band] with i e r h
  have l := cos_sheet h.2
  karith [e, r * l, l, r]

end

/-! ## Global leading inverse Lipschitz -/

/-- Horizontal projection of the great circle is a rotation. -/
def turn [Zoom] (x a b : K) : K × K :=
  (a*x.cos - b*x.sin, a*x.sin + b*x.cos)

theorem turn_unit [Zoom] (w : Copy) (x a t : K) :
    turn x (a.sin*t.cos) (-(w.sign * t.sin)) =
      (unit w x a t 0, unit w x a t 1) := by
  simp [turn, unit, polar, east]
  constructor <;> karith

private theorem chord [Zoom] (x y a b c d : K) :
    ((turn y c d).1 - (turn x a b).1 - ((c-a)*y.cos - (d-b)*y.sin))^2 +
    ((turn y c d).2 - (turn x a b).2 - ((c-a)*y.sin + (d-b)*y.cos))^2 =
    (a^2+b^2)*2*(1 - K.cos (y-x)) := by
  have h : K.cos (y-x) = y.cos*x.cos - y.sin * -x.sin := by
    rw [sub_eq_add_neg, K.cos_add, K.cos_neg, K.sin_neg]
  rw [h]
  suffices h : (a*(y.cos-x.cos)-b*(y.sin-x.sin))^2 +
      (a*(y.sin-x.sin)+b*(y.cos-x.cos))^2 =
      (a^2+b^2)*2*(1-(y.cos*x.cos-y.sin * -x.sin)) by
    rw [← h]
    simp only [turn]
    congr 2 <;> karith
  karith [K.sin_sq_add_cos_sq x * (a^2+b^2), K.sin_sq_add_cos_sq y * (a^2+b^2)]

private theorem chord_four [Zoom] (x : K) :
    1 - x.cos = 8 * K.sin (x/4)^2 * K.cos (x/4)^2 := by
  have h : 1 - x.cos = 2 * K.sin (x/2)^2 := by
    rw [one_cos, sin_eq]; karith
  rw [h, show x/2=x/4+x/4 by karith, K.sin_add]
  karith

section
variable [Overcast] [IntegrationTheory] [ElemTheory]

private theorem chord_mag {x : HK} (g : Fell (|x| ≤ K.pi)) :
    1 - x.cos ≐ᶜ x^2 := by
  have m : Moment (x/4) := by
    refine g.mono (fun h => ?_)
    have p : K.pi ≤ 4 := by
      simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
    exact abs_le.mpr ⟨by karith [(abs_le.mp h).1,p], by karith [(abs_le.mp h).2,p]⟩
  rfast [Fell.of_forall (chord_four x), m.sin, m.cos]

private theorem quarter {x y a b c d r : HK} (g : Fell (|y-x| ≤ K.pi))
    (e : (turn y c d).1 - (turn x a b).1 ≲ᶜ r)
    (f : (turn y c d).2 - (turn x a b).2 ≲ᶜ r)
    (u : c-a ≲ᶜ r) (v : d-b ≲ᶜ r) :
    a*(y-x) ≲ᶜ r := by
  have h : (a^2+b^2)*2*(1-K.cos (y-x)) ≲ᶜ r^2 := by
    rfast [Fell.of_forall (chord x y a b c d), e, f, u, v,
      Fell.of_forall y.abs_sin_le_one, Fell.of_forall y.abs_cos_le_one]
  rfast [h, chord_mag g]

omit [IntegrationTheory] [ElemTheory] in
theorem product_change {a b c d r : HK}
    (h : (a-c)*b ≲ᶜ r) (k : (b-d)*c ≲ᶜ r) :
    a*b-c*d ≲ᶜ r := by
  have e : Fell (a*b-c*d = (a-c)*b+(b-d)*c) := .of_forall (by intro; karith)
  rfast [e,h,k]

variable [GenericTheory]

private theorem longitude {w : Wing} {p x y a b t u r : HK}
    (s : Strip p a t) (q : Strip p b u) (g : Fell (|y-x| ≤ K.pi))
    (d : size (unit w y b u - unit w x a t) ≲ᶜ r)
    (da : b-a ≲ᶜ r) (dt : u-t ≲ᶜ r) :
    p*(y-x) ≲ᶜ r := by
  have e : b.sin*u.cos - a.sin*t.cos ≲ᶜ r := by
    apply product_change
    · rfast [s.mo.sin_diff q.mo, da, q.t.cos]
    · rfast [s.t.cos_diff q.t, dt, s.t.bd, q.t.bd, s.opening, s.width]
  have f : -(w.sign*u.sin) - -(w.sign*t.sin) ≲ᶜ r := by
    simp only [neg_sub_neg, ← mul_sub]
    rfast [sign_same w, q.t.sin_diff s.t, dt]
  have k : (a.sin*t.cos)*(y-x) ≲ᶜ r := by
    apply quarter g _ _ e f
    · simpa only [turn_unit] using (Cost.vec_diff.mp d).1
    · simpa only [turn_unit] using (Cost.vec_diff.mp d).2.1
  rfast [s.opening, s.t.cos, k]

omit [GenericTheory] in
private theorem meridian_test {p a b t u r : HK} {w : Wing}
    (s : Strip p a t) (q : Strip p b u)
    (dn : dropZ b u - dropZ a t ≲ᶜ r)
    (dr : radial p w b u - radial p w a t ≲ᶜ r) :
    b-a ≲ᶜ r/p^2 ∧ u-t ≲ᶜ r/p^2 := by
  obtain ⟨m,h,k⟩ := secant w s q
  have j := k.lower s.width
  constructor
  · rfast [h.mono (fun e => Box.Maps.first e), dn, dr, j, s.width,
      k.b, k.d, s.t.bd, q.t.bd]
  · rfast [h.mono (fun e => Box.Maps.second e), dn, dr, j, s.width, k.c, k.a]

private theorem leading_inverse {p r : HK} {w : Wing} {z y : HP}
    (s : Strip p (z.1 1) z.2) (q : Strip p (y.1 1) y.2)
    (g : Fell (|y.1 0 - z.1 0| ≤ K.pi))
    (h : size (orbit p w y - orbit p w z) ≲ᶜ r) :
    size (y-z) ≲ᶜ r/p^3 := by
  obtain ⟨e,n,b⟩ := Cost.state_diff.mp h
  dsimp only [orbit] at e n b
  have v := (Cost.vec_diff.mp n).2.2
  simp only [unit_last] at v
  change (y.1 1).cos * y.2.cos - (z.1 1).cos * z.2.cos ≲ᶜ r at v
  obtain ⟨ad,td⟩ := meridian_test s q (by
    simp only [dropZ, sub_sub_sub_cancel_left]
    rfast [v]) b
  have hp := s.width
  have sz : r ≲ᶜ r/p^2 := by rfast [hp]
  have l := longitude s q g (n.trans sz) ad td
  change _ + K.sqrt 27 * y.2 - (_ + K.sqrt 27 * z.2) ≲ᶜ r at e
  simp only [add_sub_add_comm, ← mul_sub] at e
  apply Cost.par_diff.mpr
  rfast [l,ad,td,hp,e]

end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]

theorem Visit.lips {y : HP} (v : Visit p d w c z) (w' : Visit p d w c y)
    (g : Fell (|y.1 0 - z.1 0| ≤ K.pi)) :
    size (y-z) ≲ᶜ size (c y - c z) / p^3 := by
  have m : size ((orbit p w y - orbit p w z) - (c y - c z)) ≲ᶜ size (y-z)*(p^500*d) := by
    apply CBound.of_le
    filter_upwards [v.fit,v.scale.1.1,v.band,w'.band] with i h hp hz hy
    rw [abs_of_nonneg (size_nonneg _)]
    exact (h.drift hp hz hy).trans (le_abs_self _)
  have e : size (orbit p w y - orbit p w z) ≲ᶜ size (c y - c z) + size (y-z)*(p^500*d) := by
    have n := Cost.nonneg (c y - c z)
    have j := Cost.nonneg (y-z)
    exact Cost.approx (m.trans (by rfast [n,j,v.scale])) (by rfast [n,j,v.scale])
  rfast [leading_inverse v.strip w'.strip g e, v.scale]

/-- Inverse Lipschitz across the whole band. -/
theorem Weave.lips (h : Weave p d w c) :
    Fell (∀ z ∈ band p, ∀ y ∈ band p,
      |y.1 0 - z.1 0| ≤ K.pi → size (y-z) ≤ size (c y - c z) / p^6) := by
  drip z hz y hy g
  rfast [Visit.lips ⟨h,hz⟩ ⟨h,hy⟩ g, Cost.nonneg (c y - c z), h.scale]
end

/-! ## Local coverage -/

section
variable [Zoom]

/-- Forget vertical coordinate, to work in equal dimensions. -/
def flatten : State K →ₗ[K] Param K where
  toFun x := (![x.1, x.2.1 0, x.2.1 1], x.2.2)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl

variable [GenericTheory]

theorem flatten_le (x y : State K) :
    size (flatten x - flatten y) ≤ size (x-y) := by
  rw [← map_sub, Cost.par_le]
  obtain ⟨a,b,c⟩ := (Cost.state_le (x := x-y)).mp le_rfl
  exact ⟨⟨a,(Cost.get _ 0).trans b,(Cost.get _ 1).trans b⟩,c⟩

theorem ball_band {p : K} (small : p^10 ≤ 0.01*p ∧ p^10 ≤ 0.001) {z : Param K}
    (hz : z ∈ sheet p) {x : Param K} (hx : size (x-z) ≤ p^10) :
    x ∈ band p := by
  obtain ⟨⟨_,a,_⟩,t⟩ := Cost.par_le.mp hx
  change |x.1 1 - z.1 1| ≤ p^10 at a
  change |x.2 - z.2| ≤ p^10 at t
  obtain ⟨al,ar⟩ := abs_le.mp a
  obtain ⟨tl,tr⟩ := abs_le.mp t
  obtain ⟨bl,br⟩ := abs_le.mp hz.2
  refine ⟨⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩
  · karith [al,small.1,hz.1.1]
  · karith [ar,small.1,hz.1.2]
  · karith [tl,small.2,bl]
  · karith [tr,small.2,br]

private theorem ball_close {p : K} (small : 2*p^10 ≤ K.pi) {z x y : Param K}
    (hx : size (x-z) ≤ p^10) (hy : size (y-z) ≤ p^10) :
    |x.1 0 - y.1 0| ≤ K.pi := by
  exact (abs_sub_le _ (z.1 0) _).trans <| (add_le_add (Cost.par_le.mp hx).1.1
    ((abs_sub_comm ..).le.trans (Cost.par_le.mp hy).1.1)).trans (by karith [small])

end

section
open scoped ZoomCalc.Cloud.RGrow
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}

/-- Padding around each point of the sheet. -/
structure Padding [Zoom] (p : K) : Prop where
  pos : 0 < p
  small : p^10 ≤ 0.01*p ∧ p^10 ≤ 0.001
  pi : 2*p^10 ≤ K.pi

theorem Width.pad (h : Width p) : Fell (Padding p) := by
  have m : Fell (p^10 ≤ 0.01*p ∧ p^10 ≤ 0.001) := by rfast [h]
  have k : Fell (2*p^10 ≤ K.pi) := by rgrow [h.1,h.2]
  filter_upwards [h.1,m,k] with i a b c
  exact ⟨a,b,c⟩

variable [GenericTheory]

private theorem inflate (x y : HS) (nx : Fell (x.2.1 ⬝ᵥ x.2.1 = 1))
    (ny : Fell (y.2.1 ⬝ᵥ y.2.1 = 1))
    (hx : Fell (0.39 ≤ x.2.1 2)) (hy : Fell (0 ≤ y.2.1 2)) :
    size (x-y) ≲ᶜ size (flatten x - flatten y) := by
  let d : HK := size (flatten x - flatten y)
  obtain ⟨t,a,b,r⟩ := (Cost.par_diff (x := flatten x) (y := flatten y)).mp
    (CBound.refl d)
  apply Cost.state_diff.mpr
  refine ⟨t, Cost.vec_diff.mpr ⟨a,b,?_⟩, r⟩
  change x.2.1 0 - y.2.1 0 ≲ᶜ d at a
  change x.2.1 1 - y.2.1 1 ≲ᶜ d at b
  change x.2.1 2 - y.2.1 2 ≲ᶜ d
  obtain ⟨x0,x1,_⟩ := Cost.vec_iff.mp (Cost.unit nx)
  obtain ⟨y0,y1,_⟩ := Cost.vec_iff.mp (Cost.unit ny)
  have e : Fell ((x.2.1 2 - y.2.1 2)*(x.2.1 2 + y.2.1 2) =
      -((x.2.1 0 - y.2.1 0)*(x.2.1 0 + y.2.1 0) +
      (x.2.1 1 - y.2.1 1)*(x.2.1 1 + y.2.1 1))) := by
    simp only [dotProduct, Fin.sum_univ_three] at nx ny
    filter_upwards [nx,ny] with i l m
    karith [l,m]
  rfast [a,b,x0,x1,y0,y1,e,hx,hy]

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

private theorem lip_flat (h : Weave p d w c) :
    Fell (∀ x y, x ∈ band p → y ∈ band p → |x.1 0 - y.1 0| ≤ K.pi →
      size (x-y) ≤ (p^6)⁻¹ * size (flatten (c x) - flatten (c y))) := by
  drip x y hx hy g
  have s : Visit p d w c x := ⟨h,hx⟩
  have q : Visit p d w c y := ⟨h,hy⟩
  have e := inflate _ _ s.unit_norm q.unit_norm s.north
    (q.north.mono fun k => (by karith [k]))
  rfast [e, Cost.nonneg (flatten (c x) - flatten (c y)), q.lips s g, h.scale]

theorem Weave.inverse (h : Weave p d w c) :
    Fell (∀ z ∈ sheet p, ∀ b : State K, b.2.1 ⬝ᵥ b.2.1 = 1 → size (b-c z) ≤ p^25 →
      ∃ y ∈ band p, c y = b ∧ size (y-z) ≤ size (b-c z) / p^6) := by
  drip z hz b nb small
  have v := h.visit hz
  have err : Fell (2 * (p^6)⁻¹ * p^25 < p^10) := by rfast [h.scale]
  have e : Fell (∃ y ∈ band p, flatten (c y) = flatten b ∧
      size (y-z) ≤ size (b-c z) / p^6) := by
    filter_upwards [lip_flat h, h.scale.1.pad, err, hz, small, h.fit] with i l k r m sm f
    have pos := inv_pos.mpr (pow_pos k.pos 6)
    have bd x y (hx : size (x-z) ≤ p^10) (hy : size (y-z) ≤ p^10) :=
      l x y (ball_band k.small m hx) (ball_band k.small m hy) (ball_close k.pi hx hy)
    have target : 2 * (p^6)⁻¹ * size (flatten b - flatten (c z)) < p^10 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((flatten_le ..).trans sm)
        (mul_nonneg (by karith) pos.le)) r
    obtain ⟨y,hit,near⟩ := open_ball rfl pos
      ((f.lifts.linear flatten).mono (fun _ hx => ball_band k.small m hx))
      (fun _ hx => (f.hol (ball_band k.small m hx.le)).linear flatten)
      bd (flatten b) target
    refine ⟨y, ball_band k.small m ?_, hit, ?_⟩
    · karith [near, target, size_nonneg (y-z)]
    · rw [div_eq_inv_mul]
      exact near.trans (mul_le_mul_of_nonneg_left (flatten_le ..) pos.le)
  obtain ⟨y,hy⟩ := fell_exists.mp e
  have q : Visit p d w c y := ⟨h,hy.left⟩
  have yn : Fell (0 ≤ b.2.1 2) := by
    have tiny : Fell (p^25 ≤ 0.1) := by rfast [h.scale]
    filter_upwards [v.north,small,tiny] with i l k e
    have t : |b.2.1 2 - (c z).2.1 2| ≤ 0.1 :=
      (Cost.get _ 2).trans (Cost.state_le.mp (k.trans e)).2.1
    karith [l,(abs_le.mp t).1]
  have diff := inflate _ _ q.unit_norm nb q.north yn
  have zero : Fell (size (flatten (c y) - flatten b) = 0) :=
    hy.mono fun k => by rw [k.2.1, sub_self, size_zero]
  have exact0 : Fell (size (c y - b) = 0) := by rfast [zero,diff]
  filter_upwards [hy, exact0] with i k e
  exact ⟨y,k.1,sub_eq_zero.mp (size_eq_zero.mp e),k.2.2⟩

/-- Lower bound on the differential. -/
theorem Weave.expands (h : Weave p d w c) :
    Fell (∀ z ∈ sheet p, ∀ u, size u ≤ size (difZ c z u) / p^6) := by
  filter_upwards [h.fit,h.scale.1.pad,h.lips] with i f k l z hz u
  have hz0 := band_of_sheet k.pos hz
  rw [div_eq_inv_mul]
  refine Opens.expansion (inv_pos.mpr (pow_pos k.pos _)) ?_ ((f.hol hz0).hasDifZ u)
  have zz : size (z-z) < p^10 := by rw [sub_self, size_zero]; exact pow_pos k.pos _
  filter_upwards [Opens.inside zz] with x hx
  rw [← div_eq_inv_mul]
  exact l z hz0 x (ball_band k.small hz hx.le) (ball_close k.pi hx.le zz.le)

end

/-! ## Dual estimates -/

section
variable [Zoom]

theorem variation_map (p : K) (w : Copy) (z h : Param K) :
    (Box.tangent p w (z.1 1) z.2).Maps (h.1 1) h.2
      (-((orbitVar p w z h).2.1 2)) (orbitVar p w z h).2.2 := by
  refine ⟨?_,rfl⟩
  simp only [orbitVar, Pi.add_apply, Pi.smul_apply, unitDot_last, smul_eq_mul]
  simp [Box.tangent, spin, south]
  karith

theorem variation_dot (p : K) (w : Copy) (z h : Param K) :
    unitDot w (z.1 0) (z.1 1) z.2 ⬝ᵥ (orbitVar p w z h).2.1 =
      h.2 - w.sign * (z.1 1).sin * h.1 0 := by
  simp only [orbitVar, dotProduct_add, dotProduct_smul, unitDot_spin,
    unitDot_south, unitDot_unitDot, smul_eq_mul]
  karith
end

section
variable [Overcast]

/-- Cramer estimate for approximate transfers, whether secant or tangent. -/
theorem Regular.cramer {p t u x y z r g k e : HK} {m : HB}
    (h : Regular p t u m) (w : Width p) (ht : Moment t) (hu : Moment u)
    (a : Fell (m.Maps x y z r)) (b : z-g ≲ᶜ e) (c : r-k ≲ᶜ e) :
    m.det*x - (m.D*g - m.B*k) ≲ᶜ e ∧
    m.det*y - (-m.C*g + m.A*k) ≲ᶜ e/p.sqrt := by
  have v : Fell (m.det*x - (m.D*g - m.B*k) = m.D*(z-g) - m.B*(r-k)) :=
    a.mono fun s => by karith [s.first]
  have f : Fell (m.det*y - (-m.C*g + m.A*k) = -m.C*(z-g) + m.A*(r-k)) :=
    a.mono fun s => by karith [s.second]
  constructor
  · rfast [v,b,c,h.d,h.b,ht.bd,hu.bd]
  · rfast [f,b,c,h.c,h.a,w]

private theorem cramer_scale {p d x v r j : HK} (s : Scale p d)
    (nn : Fell (0 ≤ r))
    (h : j*x - v ≲ᶜ r * p^100 * d)
    (l : Fell (0 < j) ∧ p ≲ᶜ j) :
    Fell (|x - v/j| ≤ d*r) := by
  have e : Fell (x-v/j = (j*x-v)/j) :=
    l.1.mono fun hj => by rw [sub_div, mul_div_cancel_left₀ _ hj.ne']
  rfast [e,s,h,l,nn]

end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable [GenericTheory]

theorem unit_bd (w : Wing) (z : HP) : size (unit w (z.1 0) (z.1 1) z.2) ≲ᶜ 1 :=
  Cost.unit (.of_forall (unit_unit ..))

theorem unitDot_bd (w : Wing) (z : HP) : size (unitDot w (z.1 0) (z.1 1) z.2) ≲ᶜ 1 :=
  Cost.unit (.of_forall (unitDot_unitDot ..))

theorem south_bd (z : HP) : size (south (z.1 0) (z.1 1)) ≲ᶜ 1 :=
  Cost.unit (.of_forall (south_south ..))

/-- Leading derivative upper bound. Only the radial aperture
derivative has to suffer a loss. -/
theorem Strip.var_size [IntegrationTheory] [ElemTheory] (w : Wing)
    (s : Strip p (z.1 1) z.2) (h : HP) :
    size (orbitVar p w z h) ≲ᶜ size h / p.sqrt := by
  obtain ⟨hp,ha,hf,ht⟩ := Cost.par_parts h
  have ss := s.width
  have tr : size h ≲ᶜ size h / p.sqrt := by rfast [ss]
  refine Cost.state_iff.mpr ⟨?_,?_,?_⟩
  · change h.1 2 + K.sqrt 27 * h.2 ≲ᶜ _
    rfast [tr,ht,hf]
  · apply CBound.trans _ tr
    dsimp only [orbitVar]
    refine Cost.add (Cost.add (Cost.scale ?_) (Cost.scale ?_)) (Cost.scale ?_)
    · rfast [hp, (Cost.spin_bd _).trans (unit_bd w z)]
    · change z.2.cos * h.1 1 * _ ≲ᶜ _
      rfast [ha, south_bd z, s.t.cos]
    · rfast [ht, unitDot_bd w z]
  · dsimp only [orbitVar]
    rfast [ss,ha,ht,s.slope_mag w,s.dot_bd w,s.t.bd]

theorem Strip.dot_size [IntegrationTheory] [ElemTheory] (w : Wing)
    (s : Strip p (z.1 1) z.2) :
    size (orbitDot p w z) ≲ᶜ 1 := by
  refine Cost.state_iff.mpr ⟨?_,unitDot_bd w z,s.dot_bd w⟩
  change K.sqrt 27 ≲ᶜ 1
  rfast []

namespace Visit

variable [ElemTheory] [ArcTheory]

theorem var (v : Visit p d w c z) (h : HP) :
    size (difZ c z h - orbitVar p w z h) ≲ᶜ size h * (p^500*d) := by
  apply CBound.of_le
  filter_upwards [v.fit,v.band] with i f b
  rw [abs_of_nonneg (size_nonneg _)]
  exact (f.var b _).trans (le_abs_self _)

theorem velocity (v : Visit p d w c z) :
    size (c.speed z - orbitDot p w z) ≲ᶜ p^500*d := by
  have h := v.var (0,1)
  simp only [orbitVar_time] at h
  have k : size ((0, 1) : Param K) ≲ᶜ 1 := by
    simp only [Cost.pair, size_zero, size_k]
    rfast []
  exact h.trans (by rfast [k])

variable [IntegrationTheory]

theorem dif_bd (v : Visit p d w c z) (h : HP) : size (difZ c z h) ≲ᶜ size h / p.sqrt :=
  Cost.approx ((v.var h).trans (by rfast [v.scale])) (v.strip.var_size w h)

theorem speed_bd (v : Visit p d w c z) : size (c.speed z) ≲ᶜ 1 :=
  Cost.approx (v.velocity.trans (by rfast [v.scale])) (v.strip.dot_size w)

end Visit

variable [ElemTheory] [ArcTheory] [IntegrationTheory]

theorem Weave.dual (q : Weave p d w c) :
    Fell (∀ z ∈ sheet p, ∀ h, Dual p d w (z.1 1) z.2 h (difZ c z h)) := by
  drip z hz h
  have v := q.visit hz
  have lo : Fell (size h ≤ size (difZ c z h) / p^6) :=
    (q.expands.and hz).mono fun l => l.1 z l.2 h
  have hi : Fell (size (difZ c z h) ≤ size h / p^6) := by
    rfast [q.scale, v.dif_bd h, Cost.nonneg h]
  obtain ⟨_,n,r⟩ := Cost.state_diff.mp (Cost.sym (v.var h))
  have n2 : -(orbitVar p w z h).2.1 2 - -(difZ c z h).2.1 2 ≲ᶜ size h * (p^500*d) := by
    simp only [neg_sub_neg]
    rfast [(Cost.vec_diff.mp n).2.2]
  have k := v.strip.tangent w
  obtain ⟨a,t⟩ := k.cramer v.scale.1 v.strip.t v.strip.t
    (.of_forall (variation_map p w z h)) n2 r
  have l : size h * (p^500*d) / p.sqrt ≲ᶜ size (difZ c z h) * p^100*d := by
    rfast [v.scale,lo,Cost.nonneg h]
  have nn := Cost.nonneg (difZ c z h)
  have j := k.lower v.scale.1
  have l' : size h * (p^500*d) ≲ᶜ size h * (p^500*d) / p.sqrt := by rfast [v.scale]
  have ca := cramer_scale v.scale nn (a.trans (l'.trans l)) j
  have ct := cramer_scale v.scale nn (t.trans l) j
  filter_upwards [lo,hi,ca,ct] with i low high aperture time
  exact ⟨high,low,aperture,time⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin
