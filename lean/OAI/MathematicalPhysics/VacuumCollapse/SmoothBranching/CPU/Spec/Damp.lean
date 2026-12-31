module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalFocus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exponentially damped oscillatory integrals for raw masks (Cn)

We give a contour implementation of the moment expansions in Cn2.1 / Cn5,
here constructing the raw masks for normal lenses. (No broadcast.)
Rotate both coordinates by π/(2D). This file constructs the damped integrals
on that final contour, first proving:

* absolute convergence and rapid decay estimates
* smooth dependence on q, tilt, and aperture argument
* q Taylor formula to arbitrary order
* principal exterior coefficient nonzero.

Then:

* The rotation is justified, relating these integrals to the original
  cutoff prescriptions to arbitrary order.
* We use these same integrals to compute the large-D limit and get
  regular inversion of mass via tilt parameters.
* (In separate files) we build the masks on two charts, proving execution and error claims
  at the required nonstandard scales.

For smooth dependence we first develop a small calculus for damped
integrands. The key point is that after each differentiation the
integrand is still the same exponential times a temperate factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open Function (HasTemperateGrowth)

namespace Damp

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

section Amp

/-- Damped amplitude, with exponent factored off. -/
structure Amp (φ : X → ℂ) (F : X → E) : Prop where
  temper : HasTemperateGrowth φ
  factor : ∃ A : X → E, HasTemperateGrowth A ∧ F = fun x => Complex.exp (φ x) • A x

omit [NormedSpace ℂ E] in
theorem fd_temper {f : X → E} (h : HasTemperateGrowth f) :
    HasTemperateGrowth (fderiv ℝ f) :=
  ⟨h.1.fderiv_right (by simp), fun n => by simp_rw [norm_iteratedFDeriv_fderiv]; exact h.2 _⟩

variable {φ : X → ℂ} {F : X → E}

theorem Amp.smooth (h : Amp φ F) : ContDiff ℝ ∞ F := by
  obtain ⟨hφ, A, hA, rfl⟩ := h
  exact hφ.1.cexp.smul hA.1

theorem Amp.fd (h : Amp φ F) : Amp φ (fderiv ℝ F) := by
  obtain ⟨hφ, A, hA, rfl⟩ := h
  have hL := (ContinuousLinearMap.lsmul ℝ (E := E) ℂ).flip.hasTemperateGrowth.comp hA
  have hP := (ContinuousLinearMap.compL ℝ X ℂ E).bilinear_hasTemperateGrowth hL (fd_temper hφ)
  refine ⟨hφ, _, (fd_temper hA).add hP, ?_⟩
  funext x
  have d := (hφ.1.differentiable (by simp) x).hasFDerivAt.cexp.smul
    (hA.1.differentiable (by simp) x).hasFDerivAt
  refine d.fderiv.trans ?_
  rw [Pi.add_apply, smul_add]
  congr 1
  ext v
  exact mul_smul (Complex.exp (φ x)) (fderiv ℝ φ x v) _

theorem Amp.bound (h : Amp φ F) (c : ℝ) (n : ℕ) :
    ∃ C, ∀ x, (φ x).re + ‖x‖ ≤ c → ‖F x‖ * (1+‖x‖)^n ≤ C := by
  obtain ⟨_, A, hA, rfl⟩ := h
  obtain ⟨k, C, hC, b⟩ := hA.norm_iteratedFDeriv_le_uniform 0
  refine ⟨C * (k+n).factorial * Real.exp (c+1), fun x hx => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  have h1 := b 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 := (div_le_iff₀ (by positivity)).mp
    (Real.pow_div_factorial_le_exp (1+‖x‖) (by positivity) (k+n))
  calc
    _ ≤ Real.exp (φ x).re * (C * (1+‖x‖)^k) * (1+‖x‖)^n := by gcongr
    _ = Real.exp (φ x).re * C * (1+‖x‖)^(k+n) := by rw [pow_add]; simp only [mul_assoc]
    _ ≤ Real.exp (φ x).re * C * (Real.exp (1+‖x‖) * (k+n).factorial) := by gcongr
    _ = C * (k+n).factorial * Real.exp ((φ x).re + (1+‖x‖)) := by rw [Real.exp_add (φ x).re]; ac_rfl
    _ ≤ _ := by gcongr 2; linarith only [hx]

end Amp

variable {φ : X × Y → ℂ} {F : X × Y → E}

/-- Effective exponent bound. -/
def Decays (φ : X × Y → ℂ) (s : Set X) : Prop :=
  ∃ c, ∀ x ∈ s, ∀ y, (φ (x, y)).re + ‖(x, y)‖ ≤ c

def partialX (F : X × Y → E) (p : X × Y) : X →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X Y)

theorem Amp.partialX_has (h : Amp φ F) (x : X) (y : Y) :
    HasFDerivAt (fun z => F (z, y)) (partialX F (x, y)) x := by
  have d : HasFDerivAt (fun z => (z, y)) (ContinuousLinearMap.inl ℝ X Y) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact (h.smooth.differentiable (by simp) (x, y)).hasFDerivAt.comp x d

theorem Amp.partialX_amp (h : Amp φ F) : Amp φ (partialX F) := by
  obtain ⟨A, hA, e⟩ := h.fd.factor
  let L := (ContinuousLinearMap.compL ℝ X (X × Y) E).flip (ContinuousLinearMap.inl ℝ X Y)
  refine ⟨h.temper, _, L.hasTemperateGrowth.comp hA, ?_⟩
  funext p
  unfold partialX
  rw [e]
  rfl

variable {s : Set X}

theorem Amp.rapid (h : Amp φ F) (d : Decays φ s) (n : ℕ) :
    ∃ C, ∀ x ∈ s, ∀ y, ‖F (x, y)‖ * (1+‖y‖)^n ≤ C := by
  obtain ⟨c, d⟩ := d
  obtain ⟨C, b⟩ := h.bound c n
  refine ⟨C, fun x hx y => le_trans ?_ (b _ (d x hx y))⟩
  gcongr
  exact le_max_right ..

variable [MeasurableSpace Y] {μ : Measure Y} [μ.HasTemperateGrowth]

theorem Amp.envelope (h : Amp φ F) (d : Decays φ s) (n : ℕ) :
    ∃ g : Y → ℝ, Integrable g μ ∧ ∀ x ∈ s, ∀ y, ‖F (x, y)‖ * (1+‖y‖)^n ≤ g y := by
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := μ)
  obtain ⟨C, b⟩ := h.rapid d (n+k)
  refine ⟨_, hk.const_mul C, fun x hx y => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  exact b x hx y

theorem Amp.envelope' (h : Amp φ F) (d : Decays φ s) :
    ∃ g : Y → ℝ, Integrable g μ ∧ ∀ x ∈ s, ∀ y, ‖F (x, y)‖ ≤ g y := by
  simpa only [pow_zero, mul_one] using h.envelope (μ := μ) d 0

variable [OpensMeasurableSpace Y] [SecondCountableTopology Y] {x : X}

theorem Amp.integrable (h : Amp φ F) (d : Decays φ s) (hx : x ∈ s) :
    Integrable (fun y => F (x, y)) μ := by
  obtain ⟨g, ig, b⟩ := h.envelope' (μ := μ) d
  exact ig.mono' (h.smooth.continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (b x hx))

theorem Amp.diff (h : Amp φ F) (d : Decays φ s) (hx : s ∈ 𝓝 x) :
    HasFDerivAt (fun z => ∫ y, F (z, y) ∂μ) (∫ y, partialX F (x, y) ∂μ) x := by
  have hx' := mem_of_mem_nhds hx
  obtain ⟨g, ig, b⟩ := h.partialX_amp.envelope' (μ := μ) d
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y => partialX F (z, y)) hx
    (eventually_mem_set.mpr hx |>.mono fun _ hz => (h.integrable d hz).1)
    (h.integrable d hx') (h.partialX_amp.integrable d hx').1
    (Eventually.of_forall fun y z hz => b z hz y) ig
    (Eventually.of_forall fun y z _ => h.partialX_has z y)

theorem Amp.smoothIntegral (h : Amp φ F) (d : Decays φ s) (hx : s ∈ 𝓝 x) :
    ContDiffAt ℝ ∞ (fun z => ∫ y, F (z, y) ∂μ) x := by
  refine ContDiffOn.contDiffAt (s := interior s) ?_ (interior_mem_nhds.mpr hx)
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (h.diff d (mem_interior_iff_mem_nhds.mp hz)).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun z hz =>
        (h.diff d (mem_interior_iff_mem_nhds.mp hz)).differentiableAt.differentiableWithinAt,
      by simp, (ih h.partialX_amp).congr fun z hz =>
        (h.diff d (mem_interior_iff_mem_nhds.mp hz)).fderiv⟩

theorem Amp.curve (h : Amp φ F) (d : Decays φ s)
    {f : ℝ → X} {v : X} {t : ℝ} (ht : s ∈ 𝓝 (f t)) (hf : HasDerivAt f v t)
    {G : Y → E} (hG : ∀ y, HasDerivAt (fun z => F (f z, y)) (G y) t) :
    HasDerivAt (fun z => ∫ y, F (f z, y) ∂μ) (∫ y, G y ∂μ) t := by
  have e : G = fun y => partialX F (f t, y) v :=
    funext fun y => (hG y).unique ((h.partialX_has (f t) y).comp_hasDerivAt t hf)
  rw [e, ← ContinuousLinearMap.integral_apply (h.partialX_amp.integrable d (mem_of_mem_nhds ht))]
  exact (h.diff d ht).comp_hasDerivAt t hf

end Damp

namespace Coil

/-! ## Kernel

Interior (`side = false`): r will be the mismatch label in aperture units
to the power m. Exterior (`true`): r is the inverse. In both cases the moment
is evaluated in the *interior* variable; in exterior coordinates this gives
powers of r. We also include the phase powers for q derivatives.
-/

abbrev Plane := Fin 2 → ℝ
abbrev Tilt := ℝ × ℝ
abbrev Moment := Multiset (Fin 2)

def mon (s : Moment) (y : Plane) : ℝ := (s.map y).prod

@[simp] theorem mon_zero (y : Plane) : mon 0 y = 1 := by simp [mon]

@[simp] theorem mon_cons (i : Fin 2) (s : Moment) (y : Plane) : mon (i ::ₘ s) y = y i * mon s y :=
  by simp [mon]

@[simp] theorem mon_singleton (i : Fin 2) (y : Plane) : mon {i} y = y i := by simp [mon]

open Complex (I)
open scoped Real

def rot (D : ℕ) (τ : ℝ) : ℂ :=
  Complex.exp (↑(π / 2 * τ / D : ℝ) * I)

def a (side : Bool) (r : ℝ) : ℝ := if side then r else 1
def b (side : Bool) (r : ℝ) : ℝ := if side then 1 else r

def well (D : ℕ) (z : ℂ) (t : Tilt) (y : Plane) : ℂ :=
  z^D * ↑(focusBase D y) + (z * ↑(t.1 * y 0) + z^2 * ↑(t.2 * rad2 y))

def lag (D : ℕ) (side : Bool) (z : ℂ) (t : Tilt) (r : ℝ) (y : Plane) : ℂ :=
  I * (well D z t (a side r • y) + z^2 * ↑(b side r^2 * rad2 y))

def wave (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (z : ℂ) (t : Tilt) (r q : ℝ) (y : Plane) : ℂ :=
  Complex.exp (q * lag D side z t r y) *
    ((lag D side z t r y)^j * (z^2 * (z^s.card * mon s (a side r • y))))

def H (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (t : Tilt) (r q : ℝ) : ℂ :=
  ∫ y : Plane, wave D side s j (rot D 1) t r q y

/-! ### Attenuation -/

structure Good (D : ℕ) : Prop where
  even : Even D
  ge : 4 ≤ D

variable {D : ℕ} {τ : ℝ} {t : Tilt} {r q : ℝ} {side : Bool} {s : Moment} {j : ℕ}

theorem Good.pos (hd : Good D) : 0 < (D : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide) hd.ge

theorem rot_pow (k : ℕ) :
    rot D τ ^ k = Complex.exp (↑(π / 2 * ((k : ℝ)/D * τ)) * I) := by
  unfold rot
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem rot_pow_D (hd : Good D) :
    rot D τ ^ D = Complex.exp (↑(π / 2 * τ) * I) := by rw [rot_pow, div_self hd.pos.ne', one_mul]

@[simp] theorem rot_norm : ‖rot D τ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_im (hd : Good D) (hτ : τ ∈ Icc (0:ℝ) 1) (k : ℕ) (hk : k ≤ D) :
    (rot D τ ^ k).im ∈ Icc ((k : ℝ)/D * τ) (2 * τ) := by
  rw [rot_pow, Complex.exp_ofReal_mul_I_im]
  have hp := hτ.1
  have hx : (k : ℝ)/D * τ ≤ τ :=
    mul_le_of_le_one_left hp ((div_le_one hd.pos).mpr (by exact_mod_cast hk))
  refine ⟨Real.le_sin_mul (by positivity) (hx.trans hτ.2),
    (Real.sin_le (by positivity)).trans ?_⟩
  gcongr
  linarith only [Real.pi_le_four]

theorem plane_norm (y : Plane) : ‖y‖ = max |y 0| |y 1| := by
  rw [Pi.norm_def]
  simp [Fin.univ_succ, Real.norm_eq_abs]

theorem coord_le (y : Plane) (i : Fin 2) : |y i| ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl i

theorem focus_le (hd : Good D) (y : Plane) : ‖y‖^D ≤ focusBase D y := by
  unfold focusBase
  apply le_add_of_le_of_nonneg _ (hd.even.pow_nonneg _)
  apply le_add_of_le_of_nonneg _ (hd.even.pow_nonneg _)
  rw [plane_norm]
  cases le_total |y 1| |y 0| with
  | inl h =>
    rw [max_eq_left h, hd.even.pow_abs]
    exact le_add_of_nonneg_right (hd.even.pow_nonneg _)
  | inr h =>
    rw [max_eq_right h, hd.even.pow_abs]
    exact le_add_of_nonneg_left (hd.even.pow_nonneg _)

theorem radius_bounds (y : Plane) : rad2 y ∈ Icc (‖y‖^2) (2*‖y‖^2) := by
  constructor
  · rw [plane_norm]
    unfold rad2
    cases le_total |y 1| |y 0| with
    | inl h => rw [max_eq_left h, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    | inr h => rw [max_eq_right h, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [two_mul]
    exact add_le_add (sq_le_sq' (abs_le.mp (coord_le y 0)).1 (abs_le.mp (coord_le y 0)).2)
      (sq_le_sq' (abs_le.mp (coord_le y 1)).1 (abs_le.mp (coord_le y 1)).2)

def fee (B : ℝ) : ℝ := (6*B+2)^2 + 1 + 2*B

private theorem absorb (hd : Good D) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    2*R^2 - fee B ≤ R^D - (2*B*R + 4*B*R^2) := by
  have h : R^4 ≤ R^D+1 := by
    rcases le_total R 1 with g|g
    · exact (pow_le_one₀ hR g).trans (le_add_of_nonneg_left (by positivity))
    · exact (pow_le_pow_right₀ g hd.ge).trans (le_add_of_nonneg_right zero_le_one)
  unfold fee
  linarith only [sq_nonneg (R^2-(3*B+1)), sq_nonneg (3*B+1),
    mul_nonneg hB (show 0 ≤ 1+R^2-R by linarith only [sq_nonneg (R-1/2)]), h]

variable {B : ℝ}

private theorem im_mul (z : ℂ) (x : ℝ) : (z * (x : ℂ)).im = z.im * x := by simp

theorem well_im (hd : Good D) (hτ : τ ∈ Icc (0:ℝ) 1) (ht : ‖t‖ ≤ B) (y : Plane) :
    τ * (2*‖y‖^2 - fee B) ≤ (well D (rot D τ) t y).im := by
  have hB := (norm_nonneg t).trans ht
  have hp := hτ.1
  have ht1 : |t.1| ≤ B := (le_max_left ..).trans ht
  have ht2 : |t.2| ≤ B := (le_max_right ..).trans ht
  have e (k : ℕ) (hk : k ≤ 4) : |(rot D τ ^ k).im| ≤ 2 * τ := by
    obtain ⟨l, r⟩ := rot_im hd hτ k (hk.trans hd.ge)
    rwa [abs_of_nonneg ((by positivity : 0 ≤ (k : ℝ)/D * τ).trans l)]
  have e1 : |(rot D τ).im| ≤ 2 * τ := by simpa using e 1 (by decide)
  unfold well
  simp only [Complex.add_im, im_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (absorb hd hB (norm_nonneg y)) hp)
  conv_lhs =>
    rw [mul_sub, show τ * (2*B*‖y‖ + 4*B*‖y‖^2) =
      2*τ*(B*‖y‖) + 2*τ*(B*(2*‖y‖^2)) by ring, sub_eq_add_neg, neg_add]
  have big := (rot_im hd hτ D le_rfl).1
  rw [div_self hd.pos.ne', one_mul] at big
  apply add_le_add (mul_le_mul big (focus_le hd y) (by positivity) (hp.trans big))

  apply add_le_add
  · apply (abs_le.mp _).1
    rw [abs_mul, abs_mul]
    gcongr
    exact coord_le ..
  · have rr := radius_bounds y
    have ar : |rad2 y| ≤ 2*‖y‖^2 := by
      rw [abs_of_nonneg ((sq_nonneg _).trans rr.1)]
      exact rr.2
    apply (abs_le.mp _).1
    rw [abs_mul, abs_mul]
    gcongr
    exact e 2 (by decide)

def attenuation (D : ℕ) (side : Bool) : ℝ := if side then (D : ℝ)⁻¹ else 1

theorem attenuation_pos (hd : Good D) : 0 < attenuation D side := by
  unfold attenuation
  have := hd.pos
  split <;> positivity

def qRange : Set ℝ := Icc (1/2) 2

theorem lag_re (hd : Good D) (hτ : τ ∈ Icc (0:ℝ) 1) (ht : ‖t‖ ≤ B) (y : Plane) :
    (lag D side (rot D τ) t r y).re ≤ τ * (fee B - 2*attenuation D side*‖y‖^2) := by
  rw [lag, Complex.I_mul_re, Complex.add_im, im_mul]
  have hp := hτ.1
  have deep := (rot_im hd hτ 2 (le_trans (by decide) hd.ge)).1
  norm_num at deep
  have pos : 0 ≤ (rot D τ ^ 2).im := le_trans (by positivity) deep
  have rr := radius_bounds y
  cases side with
  | false =>
    change -((well D _ t (1 • y)).im + _) ≤ τ * (fee B - 2*1*_)
    rw [one_smul, mul_one, ← neg_sub (2*‖y‖^2), mul_neg, neg_le_neg_iff]
    exact le_add_of_le_of_nonneg (well_im hd hτ ht y)
      (mul_nonneg pos (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans rr.1)))
  | true =>
    simp only [a, b, attenuation, ↓reduceIte, one_pow, one_mul]
    rw [div_eq_mul_inv] at deep
    linarith only [well_im hd hτ ht (r • y), mul_le_mul deep rr.1 (sq_nonneg _) pos,
      mul_nonneg hp (sq_nonneg ‖r • y‖)]

theorem exponent_le (hd : Good D) (hτ : τ ∈ Icc (0:ℝ) 1) (ht : ‖t‖ ≤ B) (hq : q ∈ qRange)
    (y : Plane) :
    (↑q * lag D side (rot D τ) t r y).re ≤ 2*fee B - τ * attenuation D side * ‖y‖^2 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp := hτ.1
  have ha : 0 < attenuation D side := attenuation_pos hd
  have hb := (norm_nonneg t).trans ht
  apply le_trans (mul_le_mul_of_nonneg_left (lag_re hd hτ ht y)
    (le_trans (by norm_num) hq.1))
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hq.2 hτ.2 hp (by norm_num))
    (show 0 ≤ fee B by unfold fee; positivity),
    mul_le_mul_of_nonneg_right hq.1 (show 0 ≤ τ * attenuation D side * ‖y‖^2 by positivity)]

/-! ### Parameter calculus -/

open Damp

abbrev Param := Tilt × ℝ × ℝ

def box (B : ℝ) : Set Param := Metric.closedBall 0 B ∩ {x | x.2.2 ∈ qRange}

def exponent (D : ℕ) (side : Bool) (z : ℂ) (p : Param × Plane) : ℂ :=
  p.1.2.2 * lag D side z p.1.1 p.1.2.1 p.2

def integrand (D : ℕ) (side : Bool) (s : Moment) (j : ℕ) (z : ℂ) (p : Param × Plane) : ℂ :=
  wave D side s j z p.1.1 p.1.2.1 p.1.2.2 p.2

private theorem cost_little {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ≤ c*x^2 + c⁻¹ := by
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add, mul_inv_cancel₀ hc.ne']
  linarith only [sq_nonneg (c*x-1/2)]

theorem decays (hd : Good D) (B : ℝ) : Decays (exponent D side (rot D 1)) (box B) := by
  refine ⟨2*fee B + B + (attenuation D side)⁻¹, fun x hx y => ?_⟩
  have hB : ‖x‖ ≤ B := by simpa using hx.1
  unfold exponent
  linarith only [exponent_le (side := side) (r := x.2.1) (t := x.1)
      hd ⟨zero_le_one, le_rfl⟩ ((le_max_left ..).trans hB) hx.2 y,
    cost_little (attenuation_pos (side := side) hd) ‖y‖,
    show ‖(x, y)‖ ≤ B+‖y‖ from max_le (le_add_of_le_of_nonneg hB (norm_nonneg _))
      (le_add_of_nonneg_left ((norm_nonneg _).trans hB))]

section Temper

open Function.HasTemperateGrowth
open ContinuousLinearMap (fst snd proj)

theorem mon_temper (s : Moment) : HasTemperateGrowth (mon s) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show mon 0 = fun _ => 1 from funext mon_zero]
    exact .const _
  | cons i s ih =>
    rw [show mon _ = _ from funext (mon_cons i s)]
    exact (proj i : Plane →L[ℝ] ℝ).hasTemperateGrowth.mul ih

private theorem coord_temper (i : Fin 2) : HasTemperateGrowth (fun y : Plane => y i) :=
  (proj i : Plane →L[ℝ] ℝ).hasTemperateGrowth

theorem base_temper (D : ℕ) : HasTemperateGrowth (focusBase (𝕜 := ℝ) D) := by
  unfold focusBase
  simp only [div_eq_mul_inv]
  have h := coord_temper 0
  have g := coord_temper 1
  exact (((h.pow D).add (g.pow D)).add (((h.add g).mul (.const (2:ℝ)⁻¹)).pow D)).add
    (((h.sub g).mul (.const (2:ℝ)⁻¹)).pow D)

theorem rad_temper : HasTemperateGrowth (rad2 (𝕜 := ℝ)) :=
  ((coord_temper 0).pow 2).add ((coord_temper 1).pow 2)

theorem amp {z : ℂ} : Amp (exponent D side z) (integrand D side s j z) := by
  have hp := (fst ℝ Param Plane).hasTemperateGrowth
  have hy := (snd ℝ Param Plane).hasTemperateGrowth
  have ht := (fst ..).hasTemperateGrowth.comp hp
  have ht1 := (fst ..).hasTemperateGrowth.comp ht
  have ht2 := (snd ..).hasTemperateGrowth.comp ht
  have hrq := (snd ..).hasTemperateGrowth.comp hp
  have hr := (fst ..).hasTemperateGrowth.comp hrq
  have hq := (snd ..).hasTemperateGrowth.comp hrq
  have ha : HasTemperateGrowth (a side) := by cases side; exact .const 1; exact .id
  have hb : HasTemperateGrowth (b side) := by cases side; exact .id; exact .const 1
  have hx := (ha.comp hr).smul hy
  have hc := Complex.hasTemperateGrowth_ofReal
  have hbase := (const (z^D)).mul (hc.comp ((base_temper D).comp hx))

  have hl := (const z).mul (hc.comp (ht1.mul ((coord_temper 0).comp hx)))
  have h2 := (const (z^2)).mul (hc.comp (ht2.mul (rad_temper.comp hx)))
  have hrad := (const (z^2)).mul (hc.comp (((hb.comp hr).pow 2).mul (rad_temper.comp hy)))
  have lagOK : HasTemperateGrowth (fun p : Param × Plane => lag D side z p.1.1 p.1.2.1 p.2) :=
    (const I).mul ((hbase.add (hl.add h2)).add hrad)
  have hm := (const (z^s.card)).mul (hc.comp ((mon_temper s).comp hx))
  exact ⟨(hc.comp hq).mul lagOK, _, (lagOK.pow j).mul ((const (z^2)).mul hm), rfl⟩

end Temper

def band : Set ℝ := Ioo (1/2) 2

theorem one_band : 1 ∈ band := by norm_num [band]

theorem near_box (hq : q ∈ band) (t : Tilt) (r : ℝ) :
    ∃ B, box B ∈ 𝓝 (t, r, q) := by
  refine ⟨‖(t, r, q)‖ + 1, inter_mem (Metric.closedBall_mem_nhds_of_mem (by simp)) ?_⟩
  exact continuous_snd.snd.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds hq.1 hq.2)

theorem wave_int (hd : Good D) (hq : q ∈ band) :
    Integrable (wave D side s j (rot D 1) t r q) := by
  obtain ⟨B, hB⟩ := near_box hq t r
  exact amp.integrable (decays hd B) (mem_of_mem_nhds hB)

theorem h_smooth (hd : Good D) (hq : q ∈ band) :
    ContDiffAt ℝ ∞ (fun x : Param => H D side s j x.1 x.2.1 x.2.2) (t, r, q) := by
  obtain ⟨B, hB⟩ := near_box hq t r
  exact amp.smoothIntegral (decays hd B) hB

theorem wave_diff (z : ℂ) (y : Plane) :
    HasDerivAt (fun x => wave D side s j z t r x y) (wave D side s (j+1) z t r q y) q := by
  unfold wave
  rw [pow_succ' _ j, mul_assoc _ (_^j), ← mul_assoc _ (lag ..)]
  have h := (hasDerivAt_id' q).ofReal_comp
  apply HasDerivAt.mul_const
  simpa only [Complex.ofReal_one, one_mul] using
    (h.mul_const (lag D side z t r y)).cexp

theorem h_diff (hd : Good D) (hq : q ∈ band) :
    HasDerivAt (H D side s j t r) (H D side s (j+1) t r q) q := by
  obtain ⟨B, hB⟩ := near_box hq t r
  exact amp.curve (decays hd B) (f := fun x => (t, r, x)) hB
    ((hasDerivAt_const q t).prodMk ((hasDerivAt_const q r).prodMk (hasDerivAt_id q)))
    (fun y => wave_diff _ y)

/-! ### Gluing through infinity -/

theorem radius_scale (c : ℝ) (y : Plane) : rad2 (c • y) = c^2 * rad2 y := by
  simp only [rad2, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]

theorem lag_glue (hr : r ≠ 0) (z : ℂ) (y : Plane) :
    lag D false z t r (r⁻¹ • y) = lag D true z t r⁻¹ y := by
  simp only [lag, a, b, Bool.false_eq_true, ↓reduceIte, one_smul, radius_scale, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero 2 hr), one_pow, one_mul]

theorem wave_glue (hr : r ≠ 0) (z : ℂ) (y : Plane) :
    wave D false s j z t r q (r⁻¹ • y) = wave D true s j z t r⁻¹ q y := by
  simp only [wave, lag_glue hr, a, Bool.false_eq_true, ↓reduceIte, one_smul]

theorem plane_dilate (f : Plane → ℂ) {c : ℝ} (hc : c ≠ 0) :
    (∫ y : Plane, f y) = (c : ℂ)^2 * (∫ y : Plane, f (c • y)) := by
  rw [Measure.integral_comp_smul volume f c, show Module.finrank ℝ Plane = 2 by simp [Plane],
    abs_of_nonneg (by positivity), Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc))]

theorem h_glue (hr : r ≠ 0) :
    H D false s j t r q = (↑(r⁻¹) : ℂ)^2 * H D true s j t r⁻¹ q := by
  rw [H, H, plane_dilate _ (inv_ne_zero hr)]
  simp_rw [wave_glue hr]

/-! ### Taylor estimate in q -/

def little : Set ℝ := Icc (3/4) (3/2)

theorem little_band : little ⊆ band :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem one_little : 1 ∈ little := by norm_num [little]

theorem h_unit_bound (hd : Good D) (s : Moment) (j : ℕ) (B : ℝ) (side : Bool) :
    ∃ C, ∀ t, ‖t‖ ≤ B → ∀ r, |r| ≤ 1 → ∀ q ∈ little, ‖H D side s j t r q‖ ≤ C := by
  have K := (isCompact_closedBall (0 : Tilt) B).prod
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_Icc : IsCompact little))
  obtain ⟨C, b⟩ := K.exists_bound_of_continuousOn
    (f := fun x => H D side s j x.1 x.2.1 x.2.2)
    (fun x hx => (h_smooth hd (little_band hx.2.2)).continuousAt.continuousWithinAt)
  exact ⟨C, fun t ht r hr q hq => b (t, r, q) ⟨by simpa, by simpa, hq⟩⟩

theorem h_bound (hd : Good D) (s : Moment) (j : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, ‖t‖ ≤ B → ∀ r, ∀ q ∈ little, ‖H D false s j t r q‖ ≤ C := by
  obtain ⟨c, g⟩ := h_unit_bound hd s j B false
  obtain ⟨d, f⟩ := h_unit_bound hd s j B true
  refine ⟨max 0 (max c d), le_max_left .., fun t ht r q hq => le_max_of_le_right ?_⟩

  rcases le_total |r| 1 with h|h
  · exact le_max_of_le_left (g t ht r h q hq)
  · have hi : |r⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h
    apply le_max_of_le_right
    rw [h_glue (abs_pos.mp (lt_of_lt_of_le zero_lt_one h)), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (f t ht _ hi q hq)
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hi)

private def rem (D : ℕ) (s : Moment) (j : ℕ) (t : Tilt) (r : ℝ) (n : ℕ) (q : ℝ) : ℂ :=
  H D false s j t r q -
    ∑ i ∈ Finset.range n, (↑q-1)^i * (H D false s (j+i) t r 1 / i.factorial)

private theorem rem_one (n : ℕ) : rem D s j t r (n+1) 1 = 0 := by
  simp [rem, Finset.sum_range_succ']

private theorem rem_diff (hd : Good D) (hq : q ∈ little) (n : ℕ) :
    HasDerivAt (rem D s j t r (n+1)) (rem D s (j+1) t r n q) q := by
  unfold rem
  apply HasDerivAt.sub (h_diff hd (little_band hq))
  simp only [Finset.sum_range_succ', pow_zero, one_mul]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  rw [show j+1+i = j+(i+1) by omega]
  generalize H _ _ _ _ _ _ _ = c
  have d := ((hasDerivAt_id' q).ofReal_comp.sub_const 1).pow (i+1)
  convert! d.mul_const (c / ↑(i+1).factorial) using 1
  simp [Nat.factorial_succ]
  field_simp

private theorem rem_bound (hd : Good D) (s : Moment) (j : ℕ) (B : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t, ‖t‖ ≤ B → ∀ r, ∀ q ∈ little, ‖rem D s j t r n q‖ ≤ C * |q-1|^n := by
  induction n generalizing j with
  | zero => simpa [rem] using h_bound hd s j B
  | succ n ih =>
    obtain ⟨C, hC, g⟩ := ih (j+1)
    refine ⟨C, hC, fun t ht r q hq => ?_⟩
    have sub : uIcc 1 q ⊆ little := uIcc_subset_Icc one_little hq
    rw [pow_succ, ← mul_assoc, ← Real.norm_eq_abs (q-1),
      ← sub_zero (rem ..), ← rem_one (D := D) (s := s) (j := j) (t := t) (r := r) n]
    apply (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (rem_diff hd (sub hx) n).differentiableAt) _ left_mem_uIcc right_mem_uIcc
    intro x hx
    rw [(rem_diff hd (sub hx) n).deriv]
    apply le_trans (g t ht r x (sub hx))
    gcongr
    exact abs_sub_left_of_mem_uIcc hx

theorem taylor (hd : Good D) (s : Moment) (B : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t, ‖t‖ ≤ B → ∀ r, ∀ q ∈ little,
      ‖H D false s 0 t r q -
        ∑ i ∈ Finset.range n, (↑q-1)^i * (H D false s i t r 1 / i.factorial)‖ ≤ C * |q-1|^n := by
  simpa only [rem, zero_add] using rem_bound hd s 0 B n

/-! ### Second-coordinate symmetry -/

theorem h_odd (hd : Good D) : H D false {1} j t r q = 0 := by
  let f (i : Fin 2) (x : ℝ) := if i = 1 then -x else x
  let g (y : Plane) (i : Fin 2) := f i (y i)
  have gv : MeasurePreserving g := by
    apply measurePreserving_pi
    intro i
    unfold f
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte]
      exact Measure.measurePreserving_neg _
    · simp only [hi, ↓reduceIte]
      exact MeasurePreserving.id _
  have gi : Function.Involutive g := by
    intro y
    ext i
    by_cases h : i = 1 <;> simp [g, f, h]
  have neg (z : ℂ) (y : Plane) :
      wave D false {1} j z t r q (g y) = -wave D false {1} j z t r q y := by
    have e : focusBase D (g y) = focusBase D y := by
      simp [focusBase, g, f, hd.even.neg_pow, sub_eq_add_neg]
      exact add_right_comm ..
    simp [wave, lag, a, well, e, rad2]
    simp [g, f]
  have e := gv.integral_comp (gv.measurable.measurableEmbedding gi.injective)
    (wave D false {1} j (rot D 1) t r q)
  simp_rw [neg, integral_neg] at e
  exact neg_eq_self.mp e

/-! ### Principal exterior coefficient -/

theorem plane_mul (f g : ℝ → ℂ) :
    (∫ y : Plane, f (y 0) * g (y 1)) = (∫ x, f x) * (∫ x, g x) :=
  ((volume_preserving_piFinTwo (fun _ => ℝ)).integral_comp' (fun p => f p.1 * g p.2)).trans
    (integral_prod_mul f g)

theorem exterior (hd : Good D) (t : Tilt) : H D true 0 0 t 0 1 ≠ 0 := by
  let z := rot D 1
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  let c := -(I * z^2)
  have hc : 0 < c.re := by
    dsimp only [c]
    rw [Complex.neg_re, Complex.I_mul_re, neg_neg]
    apply lt_of_lt_of_le _ (rot_im hd ⟨zero_le_one, le_rfl⟩ 2 (le_trans (by decide) hd.ge)).1
    have := hd.pos
    positivity
  let f (x : ℝ) := Complex.exp (-c * (x : ℂ)^2)
  have e : wave D true 0 0 z t 0 1 = fun y => f (y 0) * f (y 1) * z^2 := by
    have hn : D ≠ 0 := by have := hd.ge; omega
    have he : well D z t 0 = 0 := by simp [well, focusBase, rad2, zero_pow hn]
    funext y
    simp [wave, lag, a, b, he, f, c, rad2, ← Complex.exp_add, mul_add, ← mul_assoc]
  rw [H, e, integral_mul_const, plane_mul, ← pow_two, integral_gaussian_sq_complex hc]
  exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    (ne_of_apply_ne _ hc.ne')) (pow_ne_zero _ hz)

/-! ### Tail estimates -/

theorem tail {g : Plane → ℝ} (hg : Integrable g)
    {f : Plane → ℂ} {n : ℕ} (env : ∀ y, ‖f y‖ * (1+‖y‖)^n ≤ g y)
    {d : Plane → ℂ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ y, ‖d y‖ ≤ M * ‖f y‖)
    {R : ℝ} (hR : 0 ≤ R) (zero : ∀ y, ‖y‖ ≤ R → d y = 0) :
    ‖∫ y, d y‖ * R^n ≤ M * ∫ y, g y := by
  rw [mul_comm _ (R^n), ← Real.norm_of_nonneg (pow_nonneg hR n), ← norm_smul,
    ← integral_smul, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.const_mul M) (Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hR n), mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (env y) hM)
    rcases le_total ‖y‖ R with h|h
    · rw [zero y h, norm_zero, zero_mul]
      positivity
    · rw [← mul_assoc]
      exact mul_le_mul (hd y)
        (pow_le_pow_left₀ hR (h.trans (le_add_of_nonneg_left zero_le_one)) n)
        (pow_nonneg hR n) (by positivity))

theorem box_tail (hd : Good D) (side : Bool) (s : Moment) (j : ℕ) (B : ℝ) (n : ℕ) :
    ∃ C, ∀ x ∈ box B, ∀ R : ℝ, 0 ≤ R →
      ‖H D side s j x.1 x.2.1 x.2.2 -
        ∫ y in Metric.closedBall 0 R, wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y‖ * R^n ≤ C := by
  have h := amp (D := D) (side := side) (s := s) (j := j) (z := rot D 1)
  obtain ⟨g, hg, env⟩ := h.envelope (μ := volume) (decays hd B) n
  refine ⟨1 * ∫ y, g y, fun x hx R hR => ?_⟩
  have i : Integrable (wave D side s j (rot D 1) x.1 x.2.1 x.2.2) :=
    h.integrable (decays hd B) hx
  have ms : MeasurableSet (Metric.closedBall (0 : Plane) R) := measurableSet_closedBall
  rw [H, ← integral_add_compl ms i, add_sub_cancel_left, ← integral_indicator ms.compl]
  apply tail hg (env x hx) zero_le_one _ hR
  · intro y hy
    rw [indicator_of_notMem (by simpa)]
  intro y
  rw [one_mul]
  exact norm_indicator_le_norm_self ..

theorem wave_lip (hd : Good D) (side : Bool) (s : Moment) (j : ℕ) (B : ℝ) :
    ∃ C, ∀ x ∈ box B, ∀ y y',
      ‖wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y -
        wave D side s j (rot D 1) x.1 x.2.1 x.2.2 y'‖ ≤ C * ‖y-y'‖ := by
  have h := amp (D := D) (side := side) (s := s) (j := j) (z := rot D 1)
  obtain ⟨C, g⟩ := h.fd.rapid (decays hd B) 0
  simp only [pow_zero, mul_one] at g
  refine ⟨C, fun x hx y y' => ?_⟩
  rw [show ‖y-y'‖ = ‖(x, y)-(x, y')‖ by simp [Prod.norm_def]]
  exact ((convex_singleton x).prod convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (x := (x, y')) (y := (x, y)) (fun z _ => h.smooth.differentiable (by simp) z)
    (fun z hz => g z.1 (by rw [show z.1 = x from hz.1]; exact hx) z.2)
    ⟨rfl, trivial⟩ ⟨rfl, trivial⟩

theorem mon_norm (s : Moment) (y : Plane) : |mon s y| ≤ ‖y‖^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [mon_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (coord_le y i) ih (abs_nonneg _) (norm_nonneg _)

theorem wave_angle_bound (hd : Good D) (hτ : τ ∈ Icc (0:ℝ) 1) (ht : ‖t‖ ≤ B)
    (hq : q ∈ qRange) (y : Plane) :
    ‖wave D false s 0 (rot D τ) t r q y‖ ≤
      Real.exp (2*fee B - τ * ‖y‖^2) * ‖y‖^s.card := by
  simp only [wave, pow_zero, one_mul, norm_mul, norm_pow, rot_norm, one_pow, a,
    Bool.false_eq_true, ↓reduceIte, one_smul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  apply mul_le_mul _ (mon_norm ..) (abs_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  simpa only [attenuation, Bool.false_eq_true, ↓reduceIte, mul_one] using
    exponent_le (side := false) (r := r) hd hτ ht hq y

theorem angle_envelope (B : ℝ) (s : Moment) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Plane → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ (D : ℕ), Good D → ∀ t, ‖t‖ ≤ B → ∀ r, ∀ q ∈ qRange, ∀ τ ∈ Icc (0:ℝ) 1, ∀ y : Plane,
        (τ = 1 ∨ δ ≤ τ * ‖y‖) →
        ‖wave D false s 0 (rot D τ) t r q y‖ * (1+‖y‖)^n ≤ g y := by
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure Plane))
  let N := s.card+(n+k)
  let C := Real.exp (2*fee B + (δ+δ^2)) * N.factorial / δ^N
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨_, hk.const_mul C, fun y => by positivity, fun D hd t ht r q hq τ hτ y hy => ?_⟩
  have he : 2*fee B - τ * ‖y‖^2 + δ*(1+‖y‖) ≤ 2*fee B + (δ+δ^2) := by
    rcases hy with h|h
    · rw [h]
      linarith only [sq_nonneg δ, sq_nonneg (‖y‖-δ/2)]
    · linarith only [sq_nonneg δ, mul_le_mul_of_nonneg_right h (norm_nonneg y)]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  let X := 2*fee B - τ * ‖y‖^2

  calc
    _ ≤ Real.exp X * ‖y‖^s.card * (1+‖y‖)^(n+k) :=
      mul_le_mul_of_nonneg_right (wave_angle_bound hd hτ ht hq y) (by positivity)
    _ ≤ Real.exp X * (1+‖y‖)^N := by
      rw [mul_assoc, pow_add _ s.card]
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ ≤ C := by
      have h := (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp (δ*(1+‖y‖)) (by positivity) N)
      unfold C
      rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (δ^N), ← mul_pow]
      apply le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)

/-! ### Homogeneity -/

theorem mon_scale (s : Moment) (c : ℝ) (y : Plane) : mon s (c • y) = c^s.card * mon s y := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [mon_cons, mon_cons, ih, Multiset.card_cons, Pi.smul_apply, smul_eq_mul, pow_succ]
    ac_rfl

theorem focus_scale (c : ℝ) (y : Plane) : focusBase D (c • y) = c^D * focusBase D y := by
  simp only [focusBase, Pi.smul_apply, smul_eq_mul]
  rw [← mul_add, ← mul_sub, mul_div_assoc, mul_div_assoc]
  simp only [mul_pow, ← mul_add]

theorem well_scale (z : ℂ) (c : ℝ) (y : Plane) :
    well D z t (c • y) = well D (c * z) t y := by
  unfold well
  rw [focus_scale, radius_scale, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow]
  push_cast
  ac_rfl

theorem lag_scale (z : ℂ) (c : ℝ) (y : Plane) :
    lag D side z t r (c • y) = lag D side (c*z) t r y := by
  unfold lag
  rw [smul_comm _ c, well_scale, radius_scale, mul_pow]
  push_cast
  ac_rfl

theorem wave_scale (z : ℂ) (c : ℝ) (y : Plane) :
    (c : ℂ)^2 * wave D side s j z t r q (c • y) = wave D side s j (c*z) t r q y := by
  unfold wave
  rw [lag_scale, smul_comm _ c, mon_scale, mul_pow, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
  ac_rfl

/-!
# Large-degree limit and mass inversion

Cn and Co. The aperture-center mass has a regular zero as a function
of linear and quadratic tilts. For this we pass to large degree where
the rotated integral simply becomes a square integral. The zero at
(π, 0) is easy to compute together with its invertible differential.

This file deals entirely with ordinary limits. We extract fixed radius
certificates for the root solve, for use also in its execution.
-/

open Metric

/-- Aperture-center moments. -/
def tone (D : ℕ) (s : Moment) (t : Tilt) : ℂ := H D false s 0 t 0 1

theorem tone_smooth {D : ℕ} (hd : Good D) (s : Moment) : ContDiff ℝ ∞ (tone D s) :=
  contDiff_iff_contDiffAt.mpr fun x => (h_smooth hd one_band).comp
    (f := fun t => (t, (0:ℝ), (1:ℝ)))
    (g := fun p => H D false s 0 p.1 p.2.1 p.2.2) x
    (contDiffAt_id.prodMk contDiffAt_const)

def rail1 := ContinuousLinearMap.smulRightL ℝ Tilt ℂ (ContinuousLinearMap.fst ..)
def rail2 := ContinuousLinearMap.smulRightL ℝ Tilt ℂ (ContinuousLinearMap.snd ..)

def columns (g : Moment → ℂ) : Tilt →L[ℝ] ℂ :=
  rail1 (I * g {0}) + rail2 (I * (g {0, 0} + g {1, 1}))

theorem wave_zero (D : ℕ) (t : Tilt) (s : Moment) (z : ℂ) (y : Plane) :
    wave D false s 0 z t 0 1 y =
      Complex.exp (I * well D z t y) * (z^2 * (z^s.card * mon s y)) := by
  simp [wave, lag, a, b]

theorem wave_line (D : ℕ) (t v : Tilt) (z : ℂ) (y : Plane) :
    HasDerivAt (fun s : ℝ => wave D false 0 0 z (t + s • v) 0 1 y)
      (columns (fun m => wave D false m 0 z t 0 1 y) v) 0 := by
  simp only [wave_zero]
  have w' : HasDerivAt (fun s : ℝ => well D z (t + s • v) y)
      (z * ↑(v.1 * y 0) + z^2 * ↑(v.2 * rad2 y)) 0 := by
    have lin (a b : ℝ) : HasDerivAt (fun s => a + s*b) b 0 := by
      simpa using ((hasDerivAt_id' 0).mul_const b).const_add a
    exact ((((lin t.1 v.1).mul_const (y 0)).ofReal_comp.const_mul z).add
      (((lin t.2 v.2).mul_const (rad2 y)).ofReal_comp.const_mul _)).const_add _
  convert! (w'.const_mul I).cexp.mul_const _ using 1
  rw [zero_smul, add_zero]
  simp [columns, rail1, rail2, rad2, Complex.real_smul]
  ring

theorem tone_diff {D : ℕ} (hd : Good D) (t : Tilt) :
    fderiv ℝ (tone D 0) t = columns (tone D · t) := by
  refine ContinuousLinearMap.ext fun v => ?_
  let f (s : ℝ) := t + s • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add t
  have d := ((tone_smooth hd 0).differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt 0 hf
  rw [show f 0 = t by simp [f]] at d
  obtain ⟨B, hB⟩ := near_box one_band (f 0) 0
  refine (d.unique (amp.curve (decays hd B) (f := fun s => (f s, 0, 1)) hB
    (hf.prodMk (hasDerivAt_const ..)) (fun y => wave_line D t v (rot D 1) y))).trans ?_
  have iw (m) : Integrable (wave D false m 0 (rot D 1) t 0 1) := wave_int hd one_band
  have app (g : Moment → ℂ) :
      columns g v = v.1 • (I * g {0}) + v.2 • (I * (g {0, 0} + g {1, 1})) := rfl
  simp_rw [app, Complex.real_smul]
  rw [integral_add]
  · simp only [integral_const_mul, integral_add (iw _) (iw _)]
    rfl
  · exact ((iw _).const_mul _).const_mul _
  · exact (((iw _).add (iw _)).const_mul _).const_mul _

/-! ## Passage to the square -/

def squareWave (t : Tilt) (s : Moment) : Plane → ℂ :=
  {y : Plane | ‖y‖ ≤ 1}.indicator fun y =>
    Complex.exp (I * ↑(t.1 * y 0 + t.2 * rad2 y)) * mon s y

def square (t : Tilt) (s : Moment) : ℂ :=
  ∫ y, squareWave t s y

theorem base_small {y : Plane} (hy : ‖y‖ < 1) :
    Tendsto (fun D => focusBase D y) atTop (𝓝 0) := by
  have h0 := (coord_le y 0).trans_lt hy
  have h1 := (coord_le y 1).trans_lt hy
  have hp : |(y 0 + y 1)/2| < 1 := by rw [abs_lt] at *; constructor <;> linarith
  have hm : |(y 0 - y 1)/2| < 1 := by rw [abs_lt] at *; constructor <;> linarith
  let H := @tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  simpa only [add_zero, focusBase] using (((H h0).add (H h1)).add (H hp)).add (H hm)

theorem wave_exp {D} (hd : Good D) (s : Moment) (t : Tilt) (y : Plane) :
    wave D false s 0 (rot D 1) t 0 1 y =
      ↑(Real.exp (-focusBase D y)) *
      (Complex.exp (I * (rot D 1 * ↑(t.1 * y 0) + rot D 1 ^ 2 * ↑(t.2 * rad2 y))) *
      (rot D 1 ^ 2 * (rot D 1 ^ s.card * mon s y))) := by
  have e : rot D 1 ^ D = I := by
    rw [rot_pow_D hd, mul_one]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [wave_zero, well, e, mul_add I, ← mul_assoc I I, Complex.I_mul_I, neg_one_mul,
    Complex.exp_add, mul_assoc, Complex.ofReal_exp, Complex.ofReal_neg]

theorem rot_lim : Tendsto (rot · 1) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := π / 2 * 1)).div_atTop tendsto_natCast_atTop_atTop)
  simpa only [rot, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
    (h.ofReal.mul_const I).cexp

section Limits

variable {X : Type} {l : Filter X} {D : X → ℕ} {t : X → Tilt} {t0 : Tilt}
    (hd : Tendsto D l atTop) (hg : ∀ᶠ x in l, Good (D x)) (ht : Tendsto t l (𝓝 t0))
include hd hg ht

theorem pixel_lim (s : Moment) {y : Plane} (hy : ‖y‖ ≠ 1) :
    Tendsto (fun x => wave (D x) false s 0 (rot (D x) 1) (t x) 0 1 y)
      l (𝓝 (squareWave t0 s y)) := by
  refine Tendsto.congr' (hg.mono fun x h => (wave_exp h s (t x) y).symm) ?_
  have z : Tendsto (fun x => rot (D x) 1) l (𝓝 1) := rot_lim.comp hd
  have u := ((continuous_fst.continuousAt.tendsto.comp ht).mul_const (y 0)).ofReal
  have v := ((continuous_snd.continuousAt.tendsto.comp ht).mul_const (rad2 y)).ofReal
  have h := ((((z.mul u).add ((z.pow 2).mul v)).const_mul I).cexp).mul
    ((z.pow 2).mul ((z.pow s.card).mul_const (mon s y : ℂ)))
  rcases hy.lt_or_gt with hlt|hgt
  · rw [squareWave, indicator_of_mem (show y ∈ {y : Plane | ‖y‖ ≤ 1} from hlt.le)]
    simpa only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_add,
        Function.comp_def] using (((base_small hlt).comp hd).neg.rexp.ofReal.mul h)
  · have big : Tendsto (fun x => focusBase (D x) y) l atTop :=
      tendsto_atTop_mono' l (hg.mono fun x hx => focus_le hx y)
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).comp hd)
    rw [squareWave, indicator_of_notMem (show y ∉ {y : Plane | ‖y‖ ≤ 1} from hgt.not_ge)]
    simpa only [Complex.ofReal_zero, zero_mul, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr big)).ofReal.mul h

theorem tone_lim [l.IsCountablyGenerated] (s : Moment) :
    Tendsto (fun x => tone (D x) s (t x)) l (𝓝 (square t0 s)) := by
  obtain ⟨g, ig, _, b⟩ := angle_envelope (‖t0‖ + 1) s 0 zero_lt_one
  refine tendsto_integral_filter_of_dominated_convergence g
    (hg.mono fun x hx => (wave_int hx one_band).1) ?_ ig ?_
  · filter_upwards [hg, ht.norm.eventually (ge_mem_nhds (lt_add_one _))] with x h g
    exact Eventually.of_forall fun y => by
      simpa only [pow_zero, mul_one] using
        b _ h _ g 0 1 (by norm_num [qRange]) 1 ⟨zero_le_one, le_rfl⟩ y (.inl rfl)
  · have : ∀ᵐ y : Plane, y ∉ sphere 0 1 := by simpa only [ae_iff, not_not, ofPred_mem_eq] using
      (volume.addHaar_sphere (0:Plane) 1)
    exact this.mono fun y hy => pixel_lim hd hg ht s (by simpa only [mem_sphere, dist_zero_right] using hy)

theorem derivative_lim [l.IsCountablyGenerated] :
    Tendsto (fun x => fderiv ℝ (tone (D x) 0) (t x)) l (𝓝 (columns (square t0))) := by
  refine Tendsto.congr' (hg.mono fun x hx => (tone_diff hx (t x)).symm) ?_
  exact ((rail1.continuous.tendsto _).comp ((tone_lim hd hg ht _).const_mul I)).add
    ((rail2.continuous.tendsto _).comp
      (((tone_lim hd hg ht _).add (tone_lim hd hg ht _)).const_mul I))

end Limits

/-! ## Explicit square values -/

def center : Tilt := (π, 0)

def strip (n : ℕ) : ℂ := ∫ x : ℝ in -1..1, (x : ℂ)^n * Complex.exp (π * I * x)

theorem strip_eq (n : ℕ) :
    π * I * strip n = (1 : ℂ)^n * (-1) - (-1)^n * (-1) - n * strip (n-1) := by
  let v (x : ℝ) := Complex.exp (π * I * x)
  have hu (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)^n) (n * (x : ℂ)^(n-1)) x := by
    simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.fun_pow n
  have hv (x : ℝ) : HasDerivAt v (π * I * v x) x := by
    simpa only [v, Complex.ofReal_one, mul_one, mul_comm] using
      ((hasDerivAt_id' x).ofReal_comp.const_mul (π * I)).cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (fun x _ => hu x) (fun x _ => hv x)
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by unfold v; fun_prop) ..)
  simp_rw [mul_left_comm (_^n) ((π : ℂ) * I), mul_assoc (n : ℂ), intervalIntegral.integral_const_mul] at h
  simpa [strip, v, Complex.exp_neg] using h

theorem strip0 : strip 0 = 0 := by
  have e := strip_eq 0
  norm_num at e
  exact e

theorem strip1 : π * I * strip 1 = -2 := by
  rw [strip_eq]
  norm_num [strip0]

theorem strip2 : π * I * strip 2 = -2 * strip 1 := by
  rw [strip_eq]
  norm_num

theorem square_prod (t : Tilt) (s : Moment) (f g : ℝ → ℂ)
    (e : ∀ y : Plane, Complex.exp (I * ↑(t.1*y 0 + t.2*rad2 y)) * mon s y = f (y 0) * g (y 1)) :
    square t s = (∫ x in -1..1, f x) * (∫ x in -1..1, g x) := by
  let S := Icc (-1:ℝ) 1
  have h : squareWave t s = fun y => S.indicator f (y 0) * S.indicator g (y 1) := by
    funext y
    simp only [squareWave, indicator, mem_ofPred_eq, plane_norm, max_le_iff, abs_le, e, S, mem_Icc]
    rw [ite_and, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [square, h, plane_mul, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Icc]
  simp only [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]

theorem square_seed : square 0 0 = 4 := by
  rw [square_prod _ _ (fun _ => 1) (fun _ => 1) (by simp)]
  norm_num [Complex.real_smul]

theorem square_edge (n : ℕ) (s : Moment) (g : ℝ → ℂ)
    (h : ∀ y : Plane, (mon s y : ℂ) = (y 0 : ℂ)^n * g (y 1)) :
    square center s = strip n * ∫ x in -1..1, g x := by
  refine square_prod center s _ _ (fun y => ?_)
  simp only [h, center, zero_mul, add_zero, Complex.ofReal_mul,
    ← mul_assoc I, mul_comm I (π : ℂ)]
  ac_rfl

theorem square_first (n : ℕ) (s : Moment) (h : ∀ y : Plane, mon s y = y 0 ^ n) :
    square center s = strip n * 2 := by
  rw [square_edge n s (fun _ => 1) (by simp [h])]
  norm_num [Complex.real_smul]

theorem square_root : square center 0 = 0 := by
  rw [square_first 0 _ (by simp), strip0, zero_mul]

theorem square_lever : square center {0} ≠ 0 := by
  rw [square_first 1 _ (by simp)]
  have h : strip 1 ≠ 0 := fun e => by have := strip1; rw [e] at this; norm_num at this
  exact mul_ne_zero h (by norm_num)

theorem columns_injective : Function.Injective (columns (square center)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  change v.1 • (I * square center {0}) +
      v.2 • (I * (square center {0, 0} + square center {1, 1})) = 0 at h
  rw [square_first 1 {0} (by simp), square_first 2 {0, 0} (by simp [sq]),
    square_edge 0 {1, 1} (fun x => (x : ℂ)^2) (by simp [sq]),
    strip0, zero_mul, add_zero, Complex.real_smul, Complex.real_smul] at h
  have e2 : (π : ℂ)^2 * I * strip 2 = -4*I := by
    linear_combination (π : ℂ) * strip2 + 2*I*strip1 - 2*(π : ℂ)*strip 1 * Complex.I_sq
  have e : (-4*v.1*π : ℂ) + (-8*v.2)*I = 0 := by
    linear_combination (π : ℂ)^2 * h - 2*(v.1 : ℂ)*(π : ℂ)*strip1 - 2*(v.2 : ℂ)*e2
  exact Prod.ext (by simpa using congrArg Complex.re e) (by simpa using congrArg Complex.im e)

/-- Invertible limiting differential. -/
def key : Tilt ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveOfFinrankEq (columns (square center)).toLinearMap
    columns_injective Complex.equivRealProdCLM.symm.toLinearEquiv.finrank_eq).toContinuousLinearEquiv

theorem key_eq : key.toContinuousLinearMap = columns (square center) := rfl

/-! ## Inversion on a fixed disk -/

structure Warrant (r w : ℝ) (D : ℕ) : Prop where
  good : Good D
  seed : tone D 0 0 ≠ 0
  lever : ∀ t ∈ closedBall center r, tone D {0} t ≠ 0
  inverseLip : ∃ C : ℝ, ∀ x ∈ closedBall center r, ∀ y ∈ closedBall center r,
    ‖x-y‖ ≤ C * ‖tone D 0 x - tone D 0 y‖
  cover : SurjOn (tone D 0) (closedBall center r) (closedBall 0 w)

theorem warrant : ∃ r w : ℚ, (0:ℝ) < r ∧ (0:ℝ) < w ∧ ∀ᶠ n in atTop, Warrant r w (2*n) := by
  let N := ‖key.symm.toContinuousLinearMap‖₊
  have np : 0 < N := by
    apply nnnorm_pos.mpr
    intro h
    have e := DFunLike.congr_fun h 1
    change key.symm 1 = 0 at e
    exact one_ne_zero ((map_eq_zero_iff _ key.symm.injective).mp e)
  obtain ⟨c, pc, hc⟩ := exists_between (inv_pos.mpr np)
  have D : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id
  have g : ∀ᶠ n in atTop, Good (2*n) :=
    (D.eventually (eventually_ge_atTop 4)).mono fun _ h => ⟨even_two_mul _, h⟩
  have rt := tone_lim D g (tendsto_const_nhds (x := center)) 0
  have seed := tone_lim D g (tendsto_const_nhds (x := 0)) 0
  rw [square_seed] at seed
  rw [square_root] at rt
  have both : Tendsto Prod.fst (atTop ×ˢ 𝓝 center) (atTop : Filter ℕ) := tendsto_fst
  have hl := tone_lim (D.comp both) (both.eventually g) tendsto_snd {0}
  have d := derivative_lim (D.comp both) (both.eventually g) tendsto_snd
  rw [← key_eq] at d
  obtain ⟨S, hS, T, hT, h⟩ := mem_prod_iff.mp ((d.eventually (closedBall_mem_nhds _ pc)).and
    (hl.eventually (compl_singleton_mem_nhds square_lever)))
  obtain ⟨R, pR, hR⟩ := nhds_basis_closedBall.mem_iff.mp hT
  obtain ⟨r, pr, hr⟩ := exists_rat_btwn pR

  let gain : ℝ := ((N : ℝ)⁻¹-c) * r
  have pg : 0 < gain := mul_pos (sub_pos.mpr (by exact_mod_cast hc)) pr
  obtain ⟨w, pw, hw⟩ := exists_rat_btwn (half_pos pg)
  refine ⟨r, w, pr, pw, ?_⟩
  filter_upwards [g, seed.eventually (compl_singleton_mem_nhds (by norm_num : (4:ℂ) ≠ 0)),
    rt.eventually (closedBall_mem_nhds 0 pw), hS] with n gd sd rd hn
  have b (x) (hx : x ∈ closedBall center r) : (n, x) ∈ S ×ˢ T :=
    ⟨hn, hR (closedBall_subset_closedBall hr.le hx)⟩
  have a : ApproximatesLinearOn (tone (2*n) 0) key.toContinuousLinearMap
      (closedBall center r) c := by
    intro x hx y hy
    refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => (tone_smooth gd 0).differentiable (by simp) x) ?_ hy hx
    intro z hz
    rw [← dist_eq_norm]
    exact (h (b z hz)).1
  refine ⟨gd, sd, fun x hx => (h (b x hx)).2, ?_, ?_⟩
  · refine ⟨↑((N⁻¹ - c)⁻¹), fun x hx y hy => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (a.antilipschitz (.inr hc)).le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩
  · intro x hx
    apply a.surjOn_closedBall_of_nonlinearRightInverse key.toNonlinearRightInverse pr.le Subset.rfl
    change dist x _ ≤ gain
    exact (dist_triangle x 0 _).trans ((add_le_add hx (mem_closedBall'.mp rd)).trans (by linarith only [hw]))

def domainQ : ℚ := warrant.choose
def radiusQ : ℚ := warrant.choose_spec.choose

theorem domain_pos : (0:ℝ) < domainQ := warrant.choose_spec.choose_spec.1

theorem radius_pos : (0:ℝ) < radiusQ := warrant.choose_spec.choose_spec.2.1

def Ready (D : ℕ) : Prop := Warrant domainQ radiusQ D

theorem ready : ∀ᶠ n in atTop, Ready (2*n) := warrant.choose_spec.choose_spec.2.2

def arena : Set Tilt := closedBall center domainQ

def tune (D : ℕ) := Function.invFunOn (tone D 0) arena

theorem tune_hits {D : ℕ} (h : Ready D) {z : ℂ} (hz : ‖z‖ ≤ radiusQ) :
    tune D z ∈ arena ∧ tone D 0 (tune D z) = z :=
  Function.invFunOn_pos (h.cover (by simpa))

theorem tone_lip {D : ℕ} (hd : Good D) (s : Moment) :
    ∃ C : ℝ, ∀ x ∈ arena, ∀ y ∈ arena, ‖tone D s x - tone D s y‖ ≤ C * ‖x-y‖ := by
  have f := tone_smooth hd s
  obtain ⟨C, b⟩ := (show IsCompact arena from isCompact_closedBall ..).exists_bound_of_continuousOn
    (f.continuous_fderiv (by simp)).continuousOn
  exact ⟨C, fun x hx y hy => (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => f.differentiable (by simp) x) b hy hx⟩

/-! # From rotated to real integrals

We compare true cutoff moments at large radius to the rotated,
full-space moments. Error is rapidly decaying to arbitrary order,
**uniformly in the aperture argument**, including large values.

Rotate under the cutoff; differentiation in angle makes the probe
annular, supported at large radius. For such probes attenuation
kicks in past angle parameter U⁻¹. Between there and angle zero,
a global power bound improves again and again, since differentiation
in angle stays in this class.
-/

def arc : Set ℝ := Icc 0 1

def slope (D : ℕ) : ℂ := ↑(π / 2 / D : ℝ) * I

structure Probe (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ

def step (χ : Plane → ℝ) (y : Plane) : ℝ := fderiv ℝ χ y (-y)

variable {χ : Plane → ℝ}

theorem Probe.turn (h : Probe χ) : Probe (step χ) :=
  ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_id.neg,
    (h.compact.fderiv ℝ).mono (fun _ hy h0 => hy (by rw [step, h0]; rfl))⟩

theorem step_zero {c : ℝ} (h : ∀ᶠ y in 𝓝 0, χ y = c) :
    ∀ᶠ y in 𝓝 0, step χ y = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  rw [step, (show χ =ᶠ[𝓝 y] fun _ => c from hy).fderiv_eq]
  simp

theorem Probe.bound (h : Probe χ) : ∃ C, ∀ y, |χ y| ≤ C :=
  h.compact.exists_bound_of_continuous h.smooth.continuous

structure Round where
  D : ℕ
  t : Tilt
  r : ℝ
  q : ℝ
  U : ℝ

variable (a : Round) (s : Moment)

structure Round.Ok (B : ℝ) : Prop where
  degree : Good a.D
  tilt : ‖a.t‖ ≤ B
  small : a.q ∈ little
  large : 1 ≤ a.U

def fly (z : ℂ) (y : Plane) : ℂ :=
  wave a.D false s 0 z a.t a.r a.q y

theorem fly_analytic (y : Plane) : Differentiable ℂ (fun z => fly a s z y) := by
  unfold fly wave lag well
  fun_prop

@[local fun_prop] private theorem cast_cd : ContDiff ℝ 1 Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem fly_smooth : ContDiff ℝ 1 (fun p : ℂ × Plane => fly a s p.1 p.2) := by
  have h1 := (base_temper a.D).1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have h2 := rad_temper.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have h3 := (mon_temper s).1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  simp only [pow_zero, one_mul, fly, wave, lag, well, Coil.a, Bool.false_eq_true, ↓reduceIte, one_smul]
  fun_prop

def sweep (χ : Plane → ℝ) (z : ℂ) : ℂ :=
  ∫ y, (χ (a.U⁻¹ • y) : ℂ) * fly a s z y

theorem Probe.bank (h : Probe χ) (ha : a.U ≠ 0) :
    ∃ K, IsCompact K ∧ ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∉ K,
      χ (Real.exp (-x) • a.U⁻¹ • y) = 0 := by
  let f (p : ℝ × Plane) := a.U • Real.exp p.1 • p.2
  refine ⟨f '' ((Icc (-1:ℝ) 1) ×ˢ tsupport χ),
    (isCompact_Icc.prod h.compact).image (by unfold f; fun_prop),
    fun x hx y hy => ?_⟩
  by_contra hn
  exact hy ⟨(x, _), ⟨hx, subset_tsupport χ hn⟩, by
    simp [f, Real.exp_neg, smul_inv_smul₀ (Real.exp_ne_zero _), smul_inv_smul₀ ha]⟩

theorem derive_int {F : ℝ → Plane → ℂ} {x : ℝ} {G : Plane → ℂ}
    (smooth : ContDiff ℝ 1 (Function.uncurry F))
    (compact : ∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, F z y = 0)
    (d : ∀ y, HasDerivAt (fun z => F z y) (G y) x) :
    HasDerivAt (fun z => ∫ y, F z y) (∫ y, G y) x := by
  obtain ⟨K, hK, b⟩ := compact
  have dK := hasDerivAt_setIntegral_compact (μ := volume) (x := x) (f := F) hK
    (fun _ _ => smooth.contDiffAt)
  simp_rw [(d _).deriv] at dK
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at dK
  · exact dK.congr_of_eventuallyEq (b.mono fun _ hz =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm)
  intro y hy
  exact (d y).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq (b.mono fun _ hz => hz y hy))

/-! ## The rotation identity

The integral `sweep(z)` integrates along a contour dilated by z,
with Jacobian included in the density. The cutoff is left on the
parameter plane. Differentiating in z gives `twirl(z)`. To calculate
z times this derivative, use positive dilations: by change of variable
we can differentiate just the cutoff on another contour. Hence the path
derivative replaces the cutoff with its Euler derivative.
-/

def twirl (χ : Plane → ℝ) (z : ℂ) : ℂ :=
  ∫ y, (χ (a.U⁻¹ • y) : ℂ) * deriv (fun u => fly a s u y) z

theorem twirl_curve (h : Probe χ) (ha : a.U ≠ 0)
    {f : ℝ → ℂ} (g : ContDiff ℝ 1 f) {x : ℝ} {v : ℂ} (d : HasDerivAt f v x) :
    HasDerivAt (fun z => sweep a s χ (f z)) (v * twirl a s χ (f x)) x := by
  unfold twirl sweep
  rw [← integral_const_mul]
  apply derive_int
  · exact (cast_cd.comp ((h.smooth.of_le (by simp)).comp
      ((contDiff_const (c := a.U⁻¹)).smul contDiff_snd))).mul
        ((fly_smooth a s).comp (f := fun p : ℝ × Plane => (f p.1, p.2))
          ((g.comp contDiff_fst).prodMk contDiff_snd))
  · obtain ⟨K, hK, b⟩ := h.bank a ha
    refine ⟨K, hK, Eventually.of_forall fun _ y hy => ?_⟩
    have e : χ (a.U⁻¹ • y) = 0 := by simpa using b 0 (by simp) y hy
    simp [e]
  · intro y
    rw [mul_left_comm v]
    exact ((fly_analytic a s y _).hasDerivAt.scomp x d).const_mul _

theorem radial_eq (x : ℝ) (z : ℂ) :
    sweep a s χ (Real.exp x * z) =
      ∫ y, (χ (Real.exp (-x) • a.U⁻¹ • y) : ℂ) * fly a s z y := by
  symm
  rw [plane_dilate _ (Real.exp_ne_zero x), ← integral_const_mul, sweep]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [fly]
  rw [smul_comm a.U⁻¹ (Real.exp x), Real.exp_neg,
    inv_smul_smul₀ (Real.exp_ne_zero x), mul_left_comm (_ ^ 2), wave_scale]

theorem radial_twirl (h : Probe χ) (ha : a.U ≠ 0) (z : ℂ) :
    z * twirl a s χ z = sweep a s (step χ) z := by
  let f (x : ℝ) := Real.exp x * z
  have d : HasDerivAt f z 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).exp.ofReal_comp.mul_const z)
  have curve := twirl_curve a s h ha (by unfold f; fun_prop) d
  rw [show f 0 = z by simp [f]] at curve
  apply curve.unique
  simp_rw [f, radial_eq]
  unfold sweep
  apply derive_int
  · have left : ContDiff ℝ 1 (fun p : ℝ × Plane =>
        (χ (Real.exp (-p.1) • a.U⁻¹ • p.2) : ℂ)) :=
      cast_cd.comp ((h.smooth.of_le (by simp)).comp (by fun_prop))
    exact left.mul ((fly_smooth a s).comp (f := fun p : ℝ × Plane => (z, p.2))
      ((contDiff_const (c := z)).prodMk contDiff_snd))
  · obtain ⟨K, hK, b⟩ := h.bank a ha
    refine ⟨K, hK, ?_⟩
    filter_upwards [Icc_mem_nhds (show (-1:ℝ)<0 by simp) zero_lt_one] with x hx y hy
    simp [b x hx y hy]
  · intro y
    apply HasDerivAt.mul_const
    apply HasDerivAt.ofReal_comp
    have d : HasDerivAt (fun x : ℝ => Real.exp (-x) • a.U⁻¹ • y) (-(a.U⁻¹ • y)) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.smul_const (a.U⁻¹ • y))
    simpa only [neg_zero, Real.exp_zero, one_smul, Function.comp_def, step] using
      (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 d

def path (χ : Plane → ℝ) (τ : ℝ) : ℂ := sweep a s χ (rot a.D τ)

theorem path_diff (h : Probe χ) (ha : a.U ≠ 0) (τ : ℝ) :
    HasDerivAt (path a s χ) (slope a.D * path a s (step χ) τ) τ := by
  have d : HasDerivAt (rot a.D) (slope a.D * rot a.D τ) τ := by
    have e : rot a.D = fun t : ℝ => Complex.exp (slope a.D * t) := by
      funext t; unfold rot slope; push_cast; ring_nf
    rw [e, mul_comm]
    simpa only [Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id' τ).ofReal_comp.const_mul (slope a.D)).cexp
  have curve := twirl_curve a s h ha (by unfold rot; fun_prop) d
  rw [mul_assoc, radial_twirl a s h ha] at curve
  exact curve

theorem path_bound (h : Probe χ) (ha : a.U ≠ 0) {C : ℝ}
    (b : ∀ τ ∈ arc, ‖path a s (step χ) τ‖ ≤ C) {x y : ℝ} (hx : x ∈ arc) (hy : y ∈ arc) :
    ‖path a s χ y - path a s χ x‖ ≤ ‖slope a.D‖ * C * ‖y-x‖ := by
  refine (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (path_diff a s h ha z).differentiableAt) ?_ hx hy
  intro z hz
  rw [(path_diff a s h ha z).deriv, norm_mul]
  exact mul_le_mul_of_nonneg_left (b z hz) (norm_nonneg _)

variable {B : ℝ}

theorem Round.Ok.range {a} (h : Round.Ok a B) : a.q ∈ qRange :=
  Ioo_subset_Icc_self (little_band h.small)

theorem Round.Ok.pos {a} (h : Round.Ok a B) : 0 < a.U := zero_lt_one.trans_le h.large

theorem slope_le (hd : Good a.D) : ‖slope a.D‖ ≤ 2 := by
  rw [slope, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ge : (4:ℝ) ≤ a.D := by exact_mod_cast hd.ge
  rw [div_le_iff₀ hd.pos]
  linarith only [ge, Real.pi_le_four]

/-! ## Improvement and comparison -/

theorem path_crude (B : ℝ) (h : Probe χ) :
    ∃ C, 0 ≤ C ∧ ∀ a : Round, a.Ok B → ∀ τ ∈ arc,
      ‖path a s χ τ‖ ≤ C * a.U ^ (s.card+2) := by
  let g (y : Plane) := ‖χ y‖ * (Real.exp (2*fee B) * ‖y‖^s.card)
  have ig : Integrable g := (h.smooth.continuous.norm.mul
    (continuous_const.mul (continuous_norm.pow _))).integrable_of_hasCompactSupport
      (h.compact.mono (fun _ hy hz => hy (by simp [hz])))
  refine ⟨∫ y, g y, integral_nonneg (fun _ => by unfold g; positivity), fun a ha τ hτ => ?_⟩
  rw [path, sweep, plane_dilate _ ha.pos.ne', norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha.pos.le, pow_add, ← mul_assoc, mul_comm _ (a.U^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (ig.mul_const _) (Eventually.of_forall fun y => ?_)
  rw [inv_smul_smul₀ ha.pos.ne', norm_mul, Complex.norm_real]
  apply le_trans (mul_le_mul_of_nonneg_left
    (wave_angle_bound ha.degree hτ ha.tilt ha.range (a.U • y)) (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg ha.pos.le]
  dsimp only [g]
  rw [mul_assoc ‖χ y‖ _ (a.U^_), mul_assoc _ (_^_) (a.U^_), ← mul_pow,
      mul_comm ‖y‖ a.U]
  have := ha.pos
  gcongr
  exact sub_le_self _ (mul_nonneg hτ.1 (sq_nonneg _))

theorem path_far (B : ℝ) (h : ∀ᶠ y in 𝓝 0, χ y = 0) (bd : ∃ C, ∀ y, |χ y| ≤ C) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : Round, a.Ok B → ∀ τ ∈ arc, a.U⁻¹ ≤ τ →
      ‖path a s χ τ‖ ≤ C / a.U^n := by
  obtain ⟨δ, hδ, gap⟩ := nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨M, hM⟩ := bd
  have hmp := (abs_nonneg _).trans (hM 0)
  obtain ⟨g, ig, gp, gb⟩ := angle_envelope B s n hδ
  refine ⟨(1 * ∫ y, M * g y) / δ^n, div_nonneg
    (mul_nonneg zero_le_one (integral_nonneg fun y => mul_nonneg hmp (gp y))) (by positivity),
    fun a ha τ hτ far => ?_⟩
  have hp := ha.pos
  let f (y : Plane) := (χ (a.U⁻¹ • y) : ℂ) * fly a s (rot a.D τ) y
  have z (y : Plane) (hy : ‖y‖ ≤ δ * a.U) : f y = 0 := by
    have e : χ (a.U⁻¹ • y) = 0 := by
      apply gap
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hp, mul_comm]
      exact hy
    simp [f, e]
  rw [← div_mul_eq_div_div, ← mul_pow, le_div_iff₀ (by positivity)]
  refine tail (f := f) (ig.const_mul M) ?_ zero_le_one
    (fun y => by rw [one_mul]) (by positivity) z
  intro y
  rcases le_total ‖y‖ (δ * a.U) with hy|hy
  · rw [z y hy, norm_zero, zero_mul]
    exact mul_nonneg hmp (gp y)
  · dsimp only [f]
    rw [norm_mul, Complex.norm_real, mul_assoc]
    refine mul_le_mul (hM _) (gb _ ha.degree _ ha.tilt _ _ ha.range _ hτ y (.inr ?_)) (by positivity) hmp
    exact le_trans (le_inv_mul_iff₀ hp |>.mpr (by rwa [mul_comm]))
      (mul_le_mul_of_nonneg_right far (norm_nonneg _))

theorem path_improve (B : ℝ) (h : Probe χ) (zero : ∀ᶠ y in 𝓝 0, χ y = 0) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : Round, a.Ok B → ∀ τ ∈ arc,
      ‖path a s χ τ‖ ≤ C * a.U^(s.card+2) / a.U^n := by
  induction n generalizing χ with
  | zero => simpa only [pow_zero, div_one] using path_crude s B h
  | succ n ih =>
    obtain ⟨c, pc, far⟩ := path_far s B zero h.bound (n+1)
    obtain ⟨d, pd, m⟩ := ih h.turn (step_zero zero)
    refine ⟨2*d+c, by positivity, fun a ha τ hτ => ?_⟩
    have hp := ha.pos
    let x := max τ a.U⁻¹
    have hx : x ∈ arc := ⟨hτ.1.trans (le_max_left ..),
      max_le hτ.2 (inv_le_one_of_one_le₀ ha.large)⟩
    have close : ‖τ-x‖ ≤ a.U⁻¹ := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_left ..)),
        sub_le_iff_le_add]
      exact max_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right hτ.1)
    rw [add_mul, add_div]
    refine (norm_le_norm_sub_add _ (path a s χ x)).trans (add_le_add ?_ ?_)
    · apply le_trans (path_bound a s h hp.ne' (m a ha) hx hτ)
      rw [pow_succ _ n, div_mul_eq_div_div, div_eq_mul_inv _ a.U, mul_assoc 2, mul_div_assoc 2]
      gcongr
      exact slope_le a ha.degree
    · apply le_trans (far a ha x hx (le_max_right ..))
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right pc (one_le_pow₀ ha.large))
        (by positivity)

theorem path_end (ha : a.Ok B) (h : Probe χ) :
    path a s χ 1 - H a.D false s 0 a.t a.r a.q = path a s (fun y => χ y - 1) 1 := by
  have i : Integrable (fly a s (rot a.D 1)) := wave_int ha.degree (little_band ha.small)
  obtain ⟨M, m⟩ := h.bound
  have ic : Integrable (fun y => (χ (a.U⁻¹ • y) : ℂ) * fly a s (rot a.D 1) y) :=
    i.bdd_mul (Complex.continuous_ofReal.comp
        (h.smooth.continuous.comp ((continuous_const (y := a.U⁻¹)).smul continuous_id))).aestronglyMeasurable
      (c := M) (Eventually.of_forall fun y => by rw [Complex.norm_real]; exact m _)
  change (∫ y, (χ (a.U⁻¹ • y) : ℂ) * fly a s (rot a.D 1) y) - (∫ y, fly a s (rot a.D 1) y) = _
  rw [← integral_sub ic i]
  unfold path sweep
  simp_rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]

theorem path_start (B : ℝ) (h : Probe χ) (one : ∀ᶠ y in 𝓝 0, χ y = 1) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : Round, a.Ok B →
      ‖sweep a s χ 1 - H a.D false s 0 a.t a.r a.q‖ ≤ C / a.U^n := by
  obtain ⟨d, pd, g⟩ := path_improve s B h.turn (step_zero one) (s.card+2+n)
  let rest (y : Plane) := χ y - 1
  obtain ⟨M, m⟩ := h.bound
  obtain ⟨c, pc, b⟩ := path_far (χ := rest) s B (one.mono fun _ hy => sub_eq_zero.mpr hy)
    ⟨M+|1|, fun y => (abs_sub _ _).trans (by gcongr; exact m _)⟩ n
  refine ⟨2*d+c, by positivity, fun a ha => ?_⟩
  have hp := ha.pos
  have h1 : 1 ∈ arc := ⟨zero_le_one, le_rfl⟩
  have turn := path_bound a s h hp.ne' (g a ha) h1 (show 0 ∈ arc from ⟨le_rfl, zero_le_one⟩)
  rw [zero_sub, norm_neg, norm_one, mul_one, pow_add _ (s.card+2),
    div_mul_eq_div_div, mul_div_cancel_right₀ _ (by positivity)] at turn
  rw [show sweep a s χ 1 = path a s χ 0 by simp [path, rot], add_div, mul_div_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (path a s χ 1) _).trans (add_le_add
    (turn.trans (mul_le_mul_of_nonneg_right (slope_le a ha.degree) (by positivity))) ?_)
  rw [path_end a s ha h]
  exact b a ha _ h1 (inv_le_one_of_one_le₀ ha.large)

end Coil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
