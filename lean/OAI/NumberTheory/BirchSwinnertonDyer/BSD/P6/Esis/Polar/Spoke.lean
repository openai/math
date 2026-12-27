module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Radial-angular spins

Off the origin, the spin-j kernel at radius r and angle θ is $r^{-s}\exp(ij\theta)$.
At the origin it is zero. The angular test function `gobo` uses the phase
$(-i\exp(i\theta))^n$.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open MeasureTheory
open scoped Real
open Complex (I)

/-- Unitary phase, 0 at zero. -/
def bead (a : ℂ) : ℂ := a / ‖a‖

/-- Kernel of spin j. Zero at origin for all parameters. -/
def spoke (j : ℤ) (s a : ℂ) : ℂ :=
  if a = 0 then 0 else (‖a‖ : ℂ)^(-s) * (a / ‖a‖)^j

def gobo (n : ℕ) (s : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ)^(s-1) * (-I * Complex.exp (θ*I))^n

variable {a b : ℂ}

lemma bead_ne (h : a ≠ 0) : bead a ≠ 0 := by simp [bead,h]

lemma norm_bead (h : a ≠ 0) : ‖bead a‖ = 1 := by simp [bead,h]

lemma bead_mul (a b : ℂ) : bead (a*b) = bead a * bead b := by
  simp [bead, mul_div_mul_comm]

lemma bead_pos {x : ℝ} (h : 0 < x) : bead x = 1 := by simp [bead, abs_of_pos h, h.ne']

lemma bead_unit {a : ℂ} (h : ‖a‖ = 1) : bead a = a := by simp [bead,h]

lemma bead_conj (a : ℂ) : bead (conj a) = conj (bead a) := by simp [bead]

lemma bead_norm (a : ℂ) : bead a * ‖a‖ = a := by
  by_cases h : a = 0
  · simp [h]
  · exact div_mul_cancel₀ _ (by simp [h])



lemma conj_bead (a : ℂ) : conj (bead a) = (bead a)⁻¹ := by
  by_cases h : a = 0
  · simp [bead,h]
  · apply eq_inv_of_mul_eq_one_right
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_bead h]

variable (j : ℤ) (s : ℂ)

@[simp] lemma spoke_zero : spoke j s 0 = 0 := by simp [spoke]

lemma spoke_eq (ha : a ≠ 0) : spoke j s a = (‖a‖ : ℂ)^(-s) * bead a ^ j :=
  _root_.ite_eq_right ha

lemma norm_spoke (ha : a ≠ 0) : ‖spoke j s a‖ = ‖a‖^(-s.re) := by
  rw [spoke_eq _ _ ha, norm_mul, norm_zpow, norm_bead ha,
    Complex.norm_cpow_eq_rpow_re_of_pos (by simpa)]
  simp

lemma spoke_mul (a b : ℂ) : spoke j s (a*b) = spoke j s a * spoke j s b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rw [spoke_eq _ _ (mul_ne_zero ha hb), spoke_eq _ _ ha, spoke_eq _ _ hb,
    bead_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_zpow,
    mul_mul_mul_comm]

lemma spoke_pos {x : ℝ} (hx : 0 < x) : spoke j s x = (x:ℂ)^(-s) := by
  rw [spoke_eq _ _ (by simp [hx.ne']), bead_pos hx]
  simp [abs_of_pos hx]

lemma spoke_unit (ha : ‖a‖ = 1) : spoke j s a = a^j := by
  have : a ≠ 0 := by rintro rfl; simp at ha
  simp [spoke_eq _ _ this, bead_unit ha, ha]


lemma spoke_neg (a : ℂ) : spoke j s (-a) = (-1)^j * spoke j s a := by
  rw [← neg_one_mul a, spoke_mul, spoke_unit _ _ (by simp)]

lemma spoke_conj (a : ℂ) : spoke j s (conj a) = spoke (-j) s a := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rw [spoke_eq _ _ (by simpa), spoke_eq _ _ ha, bead_conj, conj_bead, inv_zpow, zpow_neg]
  simp

lemma conj_spoke (a : ℂ) : conj (spoke j s a) = spoke (-j) (conj s) a := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rw [spoke_eq _ _ ha, spoke_eq _ _ ha, map_mul, map_zpow₀, conj_bead,
    inv_zpow, zpow_neg, ← map_neg, Complex.cpow_conj]
  · simp
  simp [Complex.arg_ofReal_of_nonneg (norm_nonneg _), Real.pi_ne_zero.symm]


lemma spoke_exp (ha : a ≠ 0) :
    spoke j s a = Complex.exp (Real.log ‖a‖ * -s) * bead a ^ j := by
  rw [spoke_eq _ _ ha, Complex.cpow_def_of_ne_zero (by simp [ha]),
    Complex.ofReal_log (norm_nonneg _)]

lemma spoke_smooth (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => spoke j p.1 p.2) (s,a) := by
  suffices h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
      Complex.exp (Real.log ‖p.2‖ * -p.1) * bead p.2 ^ j) (s,a) from
    h.congr_of_eventuallyEq ((continuousAt_snd.eventually_ne ha).mono fun _ hp => spoke_exp _ _ hp)
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) (s,a) :=
    contDiffAt_snd.norm ℝ ha
  have hb : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => bead p.2) (s,a) := by
    simp only [bead, div_eq_mul_inv]
    exact contDiffAt_snd.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt _ hn).inv (by simp [ha]))
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffAt _ (hn.log (by simp [ha]))).mul
      contDiffAt_fst.neg).cexp.mul ?_
  cases j with
  | ofNat j => exact hb.pow _
  | negSucc j => exact (hb.pow (j+1)).inv (pow_ne_zero _ (bead_ne ha))


lemma spoke_entire (a : ℂ) :
    Differentiable ℂ (fun s => spoke j s a) := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  simp only [spoke_exp _ _ ha]
  fun_prop


variable (n : ℕ) {s : ℂ}

lemma continuous_gobo (hs : 1 < s.re) : Continuous (gobo n s) :=
  ((Complex.continuous_ofReal_cpow_const (by simpa : 0 < (s-1).re)).comp
    Real.continuous_sin).mul (by fun_prop)

lemma integrableOn_gobo (hs : 1 < s.re) : IntegrableOn (gobo n s) (Set.Ioo 0 π) :=
  ((continuous_gobo n hs).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self


/-! ## The angular kernel -/

/-- Left spin -/
def port (n : ℕ) : ℤ := if n = 0 then -1 else n+1

/-- Right spin -/
def stern (n : ℕ) : ℤ := if n = 0 then -1 else 1-n

def prism (n : ℕ) : ℂ →+* ℂ := if n = 0 then (starRingEnd ℂ) else .id _

lemma prism_real (x : ℝ) : prism n x = x := by
  unfold prism
  split <;> simp

/-- Common factor, with real height y and complex differentiated coefficient t. -/
def jiblet (n : ℕ) (y : ℝ) (t : ℂ) : ℂ := -((-I)^n) * (y:ℂ)⁻¹ * t

/-- Angular kernel with scaled row chords a,b. -/
def vane (n : ℕ) (s : ℂ) (y : ℝ) (t a b : ℂ) : ℂ :=
  jiblet n y t * spoke (port n) s a * spoke (stern n) s b

variable (y : ℝ) (t : ℂ)

lemma parity_port : (-1:ℂ)^port n = (-1)^(n+1) := by
  unfold port
  split
  · subst n; norm_num
  simp [zpow_add₀,pow_succ]

lemma vane_neg (s a b : ℂ) :
    vane n s y t (-a) b = (-1)^(n+1) * vane n s y t a b := by
  rw [vane,spoke_neg, parity_port,vane]
  ring


private lemma spoke_cross (ha : a ≠ 0) (hb : b ≠ 0) (s : ℂ) :
    spoke (port n) s a * spoke (stern n) s b =
    (‖a*b‖:ℂ)^(-s) * prism n (bead (a*b)) * (bead a / bead b)^n := by
  rw [spoke_eq _ _ ha, spoke_eq _ _ hb, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  unfold port stern prism
  split
  · subst n
    rw [conj_bead, bead_mul, mul_inv, pow_zero]
    simp only [zpow_neg,zpow_one]
    ring
  rw [bead_mul,RingHom.id_apply,zpow_add₀ (bead_ne ha), zpow_sub₀ (bead_ne hb),
    zpow_natCast,zpow_natCast,zpow_one,zpow_one,div_pow]
  ring

private lemma wing_radial {θ d : ℝ}
    (hd : 0 < d) (h : Real.sin θ * ‖a*b‖ = d) :
    gobo n s θ * ((d:ℂ)^(-s)*d) =
      (‖a*b‖:ℂ)^(-s) * (-I * Complex.exp (θ*I))^n * ‖a*b‖ := by
  have ht := pos_of_mul_pos_left (h.symm ▸ hd) (norm_nonneg (a*b))
  have ht' : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have e : (Real.sin θ : ℂ)^(s-1) * (Real.sin θ : ℂ)^(-s) * Real.sin θ = 1 := by
    rw [← Complex.cpow_add _ _ ht', show s-1+-s=-1 by ring, Complex.cpow_neg,
      Complex.cpow_one, inv_mul_cancel₀ ht']
  rw [← h, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le (norm_nonneg _),
    gobo]
  linear_combination ((‖a*b‖:ℂ)^(-s) * ((-I * Complex.exp (θ*I))^n : ℂ) * ‖a*b‖) * e

/-- Positive-determinant angular identity. -/
lemma vane_gobo {y : ℝ} (hy : 0 < y) {θ d : ℝ} {w : ℂ}
    (he : bead a / bead b = Complex.exp (θ*I))
    (hd : 0 < d) (h : Real.sin θ * ‖a*b‖ = d)
    (hw : a*b*y = w*d) :
    w.normSq • vane n s y t a b = -((d:ℂ)^(-s)) * gobo n s θ * (prism n w * t) := by
  have ht := pos_of_mul_pos_left (h.symm ▸ hd) (norm_nonneg (a*b))
  have hab := norm_pos_iff.mp (pos_of_mul_pos_right (h.symm ▸ hd) ht.le)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  have hw' : bead (a*b) * ‖a*b‖ * y / d = w := by
    rw [bead_norm, hw, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  rw [← hw', map_div₀ (prism n), map_mul, map_mul, prism_real, prism_real, prism_real]
  rw [bead_norm,map_div₀,map_mul,Complex.normSq_eq_norm_sq,Complex.normSq_ofReal,Complex.normSq_ofReal]
  rw [Complex.real_smul, vane, mul_assoc (jiblet ..), spoke_cross n ha hb, he, jiblet]
  push_cast
  have hd' : (d : ℂ) ≠ 0 := by simpa using hd.ne'
  have hy' : (y : ℂ) ≠ 0 := by simpa using hy.ne'
  rw [show -((d:ℂ)^(-s)) * gobo n s θ = -(gobo n s θ * ((d:ℂ)^(-s)*d)) / d by field_simp,
    wing_radial n hd h]
  field_simp
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
