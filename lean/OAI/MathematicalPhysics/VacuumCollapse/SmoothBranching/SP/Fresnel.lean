module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Stationary phase: Fresnel formula and Gaussian moments

Core of the quadratic Fourier argument in Ci3.3 (stationary phase with growing
dimension). The bounds keep dimension and high derivative cost visible. Uses
angular frequency.

* `Good H`: nonsingular symmetric real matrix.
* `fre H`: full Fresnel factor (including determinant magnitude), via a
  log-derivative integral. We diagonalize to get its spectral formula and
  crude bounds for matrix inverses along the path.
* `fresnel`: exact multiplier identity for amplitudes given in Fourier
  synthesis form. Proof: diagonalize; regularize with convergent Gaussians;
  apply Fubini and the classical Gaussian formula; pass by dominated convergence.
* `wick`: explicit Gaussian-moment term via derivatives at zero.
  `error_le`: remainder bound by absolute frequency moment, by converting
  the Wick terms to frequency integrals and Taylor expanding the multiplier.
* `Rep k r A R a`: packaged existence of such a Fourier representation; absolute
  mass ≤ A and kth moment (normalized with radius r) ≤ A R. Stable under linear
  substitutions (`pull`); crucially `bilin` combines products paying only one
  high moment (as in the bounded-dimensional factorization in the manuscript).
  `Rep.error_le` is an interface to the remainder bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Nonsingular symmetric matrix. -/
def Good (H : Matrix ι ι ℝ) : Prop := H.IsSymm ∧ H.det ≠ 0

omit [DecidableEq ι] in
/-- Quadratic phase with Hessian `H` (for symmetric `H`). -/
def quad (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := (x ⬝ᵥ H *ᵥ x) / 2

/-- Segment from `1` to `-I • H`. -/
def res (H : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  ((1 : ℂ) - t) • (1 : Matrix ι ι ℂ) + (-I * t) • H.map ofReal

/-- Log Fresnel prescription. -/
def logFre (H : Matrix ι ι ℝ) : ℂ :=
  -(∫ t in 0..(1 : ℝ), trace ((res H t)⁻¹ * (res H 1 - 1))) / 2

/-- Fresnel factor, including magnitude. -/
def fre (H : Matrix ι ι ℝ) : ℂ := exp (logFre H)

/-! ## Diagonalizing algebra -/

variable {𝕜 : Type} [Field 𝕜]

/-- Conjugation formula with fixed orthogonal `U`. -/
def By (U H : Matrix ι ι 𝕜) (d : ι → 𝕜) : Prop :=
  H * U = U * diagonal d

namespace By
variable {U H H' : Matrix ι ι 𝕜} {d d' : ι → 𝕜}

theorem one (U : Matrix ι ι 𝕜) : By U 1 (fun _ => 1) := by
  unfold By
  rw [one_mul, diagonal_one, mul_one]

theorem mul (h : By U H d) (h' : By U H' d') :
    By U (H * H') (fun i => d i * d' i) := by
  unfold By
  rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, diagonal_mul_diagonal]

theorem add (h : By U H d) (h' : By U H' d') :
    By U (H + H') (fun i => d i + d' i) := by
  unfold By
  rw [add_mul, h, h', ← mul_add, ← diagonal_add]

theorem sub (h : By U H d) (h' : By U H' d') :
    By U (H - H') (fun i => d i - d' i) := by
  unfold By
  rw [sub_mul, h, h', ← mul_sub, ← diagonal_sub]

theorem smul (h : By U H d) (c : 𝕜) :
    By U (c • H) (fun i => c * d i) := by
  unfold By
  rw [smul_mul_assoc, h, ← mul_smul_comm, ← diagonal_smul]
  rfl

theorem eq (h : By U H d) (o : Uᵀ * U = 1) :
    H = U * diagonal d * Uᵀ := by
  rw [← h, mul_assoc, mul_eq_one_comm.mp o, mul_one]

theorem det_eq (h : By U H d) (o : Uᵀ * U = 1) :
    H.det = ∏ i, d i := by
  rw [h.eq o, det_mul, det_mul, mul_comm _ Uᵀ.det, ← mul_assoc, ← det_mul, o,
    det_one, one_mul, det_diagonal]

theorem trace_eq (h : By U H d) (o : Uᵀ * U = 1) :
    H.trace = ∑ i, d i := by
  rw [h.eq o, trace_mul_cycle, o, one_mul, trace_diagonal]

theorem inv (h : By U H d) (o : Uᵀ * U = 1) (hd : ∀ i, d i ≠ 0) :
    By U H⁻¹ (fun i => (d i)⁻¹) := by
  have nd : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (by rw [h.det_eq o]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  let D := diagonal (fun i => (d i)⁻¹)
  have one' : diagonal d * D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal,
      show (fun i => d i * (d i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ (hd i),
      diagonal_one]
  change H⁻¹ * U = U * D
  calc
    _ = H⁻¹ * (H * U * D) := by rw [h, mul_assoc U, one', mul_one]
    _ = _ := by rw [mul_assoc H, ← mul_assoc, nonsing_inv_mul H nd, one_mul]

end By

/-- An orthogonal diagonalization of a nonsingular real symmetric matrix. -/
structure DiagBy (H U : Matrix ι ι ℝ) (d : ι → ℝ) : Prop where
  orth : Uᵀ * U = 1
  diag : By U H d
  nz : ∀ i, d i ≠ 0

variable {H U : Matrix ι ι ℝ} {d : ι → ℝ}

theorem Good.diag (g : Good H) : ∃ U d, DiagBy H U d := by
  have h : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact g.1
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let d := h.eigenvalues
  have tu : star U = Uᵀ := conjTranspose_eq_transpose_of_trivial _
  have ou : Uᵀ * U = 1 := tu ▸ h.eigenvectorUnitary.property.1
  have hu : H = U * diagonal d * star U := h.spectral_theorem
  have hd : By U H d := by
    unfold By
    calc
      _ = U * diagonal d * star U * U := congrArg (· * U) hu
      _ = _ := by rw [tu, mul_assoc, ou, mul_one]
  have nd : (∏ i, d i) ≠ 0 := (hd.det_eq ou) ▸ g.2
  exact ⟨U, d, ou, hd, fun i => Finset.prod_ne_zero_iff.mp nd i (Finset.mem_univ _)⟩

theorem DiagBy.inv (h : DiagBy H U d) : DiagBy H⁻¹ U (fun i => (d i)⁻¹) :=
  ⟨h.orth, h.diag.inv h.orth h.nz, fun i => inv_ne_zero (h.nz i)⟩

/-- One diagonal entry of the resolvent path. -/
def z (x t : ℝ) : ℂ := (1 - t) + (-I * t) * x

/-- Endpoint. -/
def m (x : ℝ) : ℂ := -I * x

theorem z_re (x t : ℝ) : (z x t).re = 1 - t := by simp [z]

theorem z_im (x t : ℝ) : (z x t).im = -t * x := by simp [z]

theorem z_zero (x : ℝ) : z x 0 = 1 := by simp [z]

theorem z_one (x : ℝ) : z x 1 = m x := by simp [z, m]

theorem z_slit {x t : ℝ} (hx : x ≠ 0) (ht : t ≤ 1) : z x t ∈ slitPlane := by
  rcases ht.lt_or_eq with h|h
  · exact Or.inl (by rw [z_re]; exact sub_pos.mpr h)
  · subst t
    exact Or.inr (by rw [z_im, neg_one_mul]; exact neg_ne_zero.mpr hx)

theorem z_ne {x t : ℝ} (hx : x ≠ 0) (ht : t ≤ 1) : z x t ≠ 0 :=
  slitPlane_ne_zero (z_slit hx ht)

theorem z_deriv (x t : ℝ) : HasDerivAt (z x) (m x - 1) t := by
  have h := ofRealCLM.hasDerivAt (x := t)
  have d := (h.const_sub 1).add ((h.const_mul (-I)).mul_const (x : ℂ))
  have e : -ofRealCLM 1 + (-I * ofRealCLM 1) * x = m x - 1 := by
    rw [show ofRealCLM 1 = 1 from ofReal_one, mul_one]
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  exact e ▸ d

theorem DiagBy.corth (h : DiagBy H U d) :
    (U.map ofReal)ᵀ * (U.map ofReal) = 1 := by
  change Uᵀ.map ofRealHom * U.map ofRealHom = _
  rw [← Matrix.map_mul, h.orth, Matrix.map_one]
  · exact ofReal_zero
  · exact ofReal_one

theorem DiagBy.res_by (h : DiagBy H U d) (t : ℝ) :
    By (U.map ofReal) (res H t) (fun i => z (d i) t) := by
  have b : By (U.map ofReal) (H.map ofReal) (fun i => ofReal (d i)) := by
    change H.map ofRealHom * U.map ofRealHom = U.map ofRealHom * _
    rw [← Matrix.map_mul, h.diag, Matrix.map_mul, Matrix.diagonal_map]
    · rfl
    · exact ofReal_zero
  have e := ((By.one (U.map ofReal)).smul ((1 : ℂ) - t)).add (b.smul (-I * t))
  simp only [mul_one] at e
  exact e

theorem DiagBy.inv_res_by (h : DiagBy H U d) {t : ℝ} (ht : t ≤ 1) :
    By (U.map ofReal) (res H t)⁻¹ (fun i => (z (d i) t)⁻¹) :=
  (h.res_by t).inv h.corth (fun i => z_ne (h.nz i) ht)

theorem Good.det_res_ne (g : Good H) {t : ℝ} (ht : t ≤ 1) : (res H t).det ≠ 0 := by
  obtain ⟨_, _, h⟩ := g.diag
  rw [(h.res_by t).det_eq h.corth]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => z_ne (h.nz i) ht)

/-! ## Spectral formula -/

omit [Fintype ι] in
theorem continuous_res :
    Continuous (fun p : Matrix ι ι ℝ × ℝ => res p.1 p.2) := by
  have hc : Continuous (fun A : Matrix ι ι ℝ => A.map ofReal) :=
    continuous_matrix fun i j => continuous_ofReal.comp (continuous_apply_apply i j)
  exact (((continuous_const.sub (continuous_ofReal.comp continuous_snd)).smul continuous_const).add
    ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).smul (hc.comp continuous_fst)))

def slope (H : Matrix ι ι ℝ) (t : ℝ) : ℂ :=
  trace ((res H t)⁻¹ * (res H 1 - 1))

theorem continuousAt_slope (g : Good H) {t : ℝ} (ht : t ≤ 1) :
    ContinuousAt (fun p : Matrix ι ι ℝ × ℝ => slope p.1 p.2) (H, t) := by
  have d : ContinuousAt Ring.inverse (res H t).det := by
    rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (g.det_res_ne ht)
  have c : ContinuousAt (fun p : Matrix ι ι ℝ × ℝ => (res p.1 p.2)⁻¹) (H, t) :=
    (continuousAt_matrix_inv _ d).comp (x := (H, t)) continuous_res.continuousAt
  have c' : Continuous (fun p : Matrix ι ι ℝ × ℝ => res p.1 1) :=
    continuous_res.comp (continuous_fst.prodMk continuous_const)
  exact continuous_id.matrix_trace.continuousAt.comp
    (c.mul (c'.continuousAt.sub continuousAt_const))

theorem Good.slope_int (g : Good H) : IntervalIntegrable (slope H) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => ((continuousAt_slope g ht.2).comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem DiagBy.good (h : DiagBy H U d) : Good H := by
  constructor
  · rw [Matrix.IsSymm, h.diag.eq h.orth, transpose_mul, transpose_mul, diagonal_transpose,
      transpose_transpose, ← mul_assoc]
  · rw [h.diag.det_eq h.orth]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => h.nz i)

theorem DiagBy.logFre_eq (h : DiagBy H U d) :
    logFre H = ∑ i, -log (m (d i)) / 2 := by
  let L (t : ℝ) := ∑ i, log (z (d i) t)
  have hder (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt L (slope H t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have b := (h.inv_res_by ht.2).mul ((h.res_by 1).sub (By.one _))
    rw [slope, b.trace_eq h.corth]
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    rw [z_one, mul_comm]
    exact (hasDerivAt_log (z_slit (h.nz i) ht.2)).scomp t (z_deriv (d i) t)
  change -(∫ t in 0..(1 : ℝ), slope H t) / 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder h.good.slope_int]
  simp only [L, z_one, z_zero, log_one, Finset.sum_const_zero, sub_zero,
    ← Finset.sum_div, Finset.sum_neg_distrib]

theorem DiagBy.fre_eq (h : DiagBy H U d) :
    fre H = ∏ i, exp (-log (m (d i)) / 2) := by rw [fre, h.logFre_eq, exp_sum]

theorem fre_ne (H : Matrix ι ι ℝ) : fre H ≠ 0 := exp_ne_zero _

theorem Good.fre_sq (g : Good H) :
    fre H ^ 2 = I ^ Fintype.card ι / H.det := by
  obtain ⟨U, d, h⟩ := g.diag
  rw [h.fre_eq, h.diag.det_eq h.orth, ofReal_prod]
  have c : (∏ _i : ι, I) = I ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  rw [← c, ← Finset.prod_div_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have n : m (d i) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr (h.nz i))
  rw [sq, ← exp_add, add_halves, exp_neg, exp_log n, m, mul_inv, inv_neg, inv_I,
    neg_neg, div_eq_mul_inv]

theorem Good.norm_fre (g : Good H) : ‖fre H‖ = (√|H.det|)⁻¹ := by
  have h := congrArg (fun z : ℂ => √‖z‖) g.fre_sq
  simpa only [norm_pow, norm_div, norm_I, one_pow, one_div, norm_real, Real.norm_eq_abs,
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)] using h

/-! ## Crude estimates, also for large dimensions -/

theorem z_inv_le {x t : ℝ} (hx : x ≠ 0) (ht : t ≤ 1) :
    ‖(z x t)⁻¹‖ ≤ 1 + |x⁻¹| := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (z_ne hx ht))]
  have h₁ : 1 - t ≤ ‖z x t‖ := by rw [← z_re x]; exact re_le_norm _
  have h₂ : t ≤ ‖z x t‖ * |x⁻¹| := by
    rw [abs_inv, ← div_eq_mul_inv, le_div_iff₀ (abs_pos.mpr hx)]
    calc
      _ ≤ |t| * |x| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |(z x t).im| := by rw [z_im, abs_mul, abs_neg]
      _ ≤ _ := abs_im_le_norm _
  rarith [h₁, h₂]

local notation "N" => (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
private theorem prod_bound {K : Type} [NormedField K] (A B : Matrix ι ι K)
    {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖A * B‖ ≤ N * (a * b) := by
  have na := (norm_nonneg _).trans ha
  have nb := (norm_nonneg _).trans hb
  rw [Matrix.norm_le_iff (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg na nb))]
  intro i j
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul
      (A.norm_entry_le_entrywise_sup_norm.trans ha)
      (B.norm_entry_le_entrywise_sup_norm.trans hb)
      (norm_nonneg _) na)

theorem DiagBy.norm_entry (h : DiagBy H U d) (i j : ι) : ‖U i j‖ ≤ 1 := by
  have b : U i j * U i j ≤ (Uᵀ * U) j j :=
    Finset.single_le_sum (f := fun k => U k j * U k j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [h.orth, Matrix.one_apply_eq] at b
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rarith [b, sq_nonneg (U i j + 1)]
  · rarith [b, sq_nonneg (U i j - 1)]

theorem DiagBy.entry_le (h : DiagBy H U d) (i : ι) : |d i| ≤ N ^ 2 * ‖H‖ := by
  have hu : ‖U‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr h.norm_entry
  have ht : ‖Uᵀ‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (fun a b => h.norm_entry b a)
  have b := prod_bound _ _ ht (prod_bound _ _ (le_refl ‖H‖) hu)
  rw [h.diag, ← mul_assoc, h.orth, one_mul, one_mul, mul_one, ← mul_assoc, ← sq] at b
  rw [← diagonal_apply_eq d i]
  exact (diagonal d).norm_entry_le_entrywise_sup_norm.trans b

theorem Good.norm_res_inv (g : Good H) {t : ℝ} (ht : t ≤ 1) :
    ‖(res H t)⁻¹‖ ≤ N ^ 2 * (1 + N ^ 2 * ‖H⁻¹‖) := by
  obtain ⟨U, d, h⟩ := g.diag
  let Uc := U.map ofReal
  have u (i j) : ‖Uc i j‖ ≤ 1 := (norm_real _).trans_le (h.norm_entry i j)
  have uf := (Matrix.norm_le_iff zero_le_one).mpr u
  have ub : ‖Ucᵀ‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (fun i j => u j i)
  have nn : 0 ≤ (1 + N ^ 2 * ‖H⁻¹‖) :=
    add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have zd : ‖diagonal (fun i => (z (d i) t)⁻¹)‖ ≤ (1 + N ^ 2 * ‖H⁻¹‖) := by
    rw [Matrix.norm_le_iff nn]
    intro i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact (z_inv_le (h.nz i) ht).trans (add_le_add le_rfl (h.inv.entry_le i))
    · rw [diagonal_apply_ne _ e, norm_zero]
      exact nn
  have b := prod_bound _ _ (prod_bound _ _ uf zd) ub
  rw [one_mul, mul_one, ← mul_assoc N, ← sq] at b
  rw [(h.inv_res_by ht).eq h.corth]
  exact b

/-! ## Fresnel multiplier identity -/

open Filter
open scoped Topology
open Micro (cis)
local notation "π" => Real.pi

/-- Real normalization preceding the integral. -/
def weight (ι : Type) [Fintype ι] (K : ℝ) : ℝ := √(K / (2 * π)) ^ Fintype.card ι

namespace Regularize

/- Gaussian regularization diagonal entries. -/

private def B (K x t : ℝ) : ℂ := ↑(K / 2) * z x t

variable {K t : ℝ}

private theorem B_pos (hK : 0 < K) (ht : t < 1) (x : ℝ) : 0 < (B K x t).re := by
  rw [B, re_ofReal_mul, z_re]
  exact mul_pos (half_pos hK) (sub_pos.mpr ht)

private theorem prefactor (hK : 0 < K) (ht : t < 1) (x : ℝ) :
    ↑(√(K / (2 * π))) * (π / B K x t) ^ (1 / 2 : ℂ) = exp (-log (z x t) / 2) := by
  have bz : B K x t ≠ 0 := ne_zero_of_re_pos (B_pos hK ht x)
  have pi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have k : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK.ne'
  have zz : (z x t).re > 0 := by rw [z_re]; exact sub_pos.mpr ht
  have za : (z x t).arg ≠ π := fun e => (arg_eq_pi_iff.mp e).1.not_gt zz
  have nz := ne_zero_of_re_pos zz
  have hw : 0 < K / (2 * π) := div_pos hK (mul_pos zero_lt_two Real.pi_pos)
  have eq : (↑(K / (2 * π)) : ℂ) * (π / B K x t) = (z x t)⁻¹ := by
    unfold B
    push_cast
    field_simp
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw, ofReal_exp,
    cpow_def_of_ne_zero (div_ne_zero pi bz)]
  rw [ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat,
    ← exp_add, ← add_mul, ← log_ofReal_mul hw (div_ne_zero pi bz),
    eq, log_inv _ za, mul_one_div]

section
omit [DecidableEq ι]

private def W (c : ι → ℂ) (y : ι → ℝ) : ℂ :=
  exp (-∑ i, c i * ↑(y i ^ 2))

private theorem W_bound {c : ι → ℂ} (hc : ∀ i, 0 < (c i).re) (y : ι → ℝ) :
    ‖W c y‖ ≤ 1 := by
  rw [W, norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos, re_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [mul_comm, re_ofReal_mul, mul_comm]
    exact mul_nonneg (hc i).le (sq_nonneg _)

private theorem W_cont (c : ι → ℂ) : Continuous (W c) :=
  continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_ofReal.comp ((continuous_apply i).pow 2))).neg)

private theorem W_contAt {c : ℝ → ι → ℂ} {s : ℝ}
    (hc : ∀ i, ContinuousAt (fun t => c t i) s) (y : ι → ℝ) :
    ContinuousAt (fun t => W (c t) y) s := by
  unfold W
  apply continuous_exp.continuousAt.comp
  apply ContinuousAt.neg
  exact tendsto_finsetSum _ fun i _ => (hc i).mul continuousAt_const

private theorem W_int {c : ι → ℂ} (hc : ∀ i, 0 < (c i).re) : Integrable (W c) := by
  unfold W
  simpa only [ofReal_pow, zero_mul, Finset.sum_const_zero, add_zero] using
    GaussianFourier.integrable_cexp_neg_sum_mul_add hc (fun _ => 0)

private theorem W_ft {c : ι → ℂ} (hc : ∀ i, 0 < (c i).re) (ξ : ι → ℝ) :
    (∫ y, W c y * cis (ξ ⬝ᵥ y)) =
      (∏ i, (π / c i) ^ (1 / 2 : ℂ)) * W (fun i => (4 * c i)⁻¹) ξ := by
  have inp (y : ι → ℝ) :
      W c y * cis (ξ ⬝ᵥ y) = exp
        (-∑ i, c i * ↑(y i) ^ 2 + ∑ i, I * ξ i * y i) := by
    simp only [W, cis, dotProduct, ofReal_sum, ofReal_mul, ofReal_pow, Finset.mul_sum,
      mul_assoc, exp_add]
  simp_rw [inp]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hc (fun i => I * ξ i),
    Finset.prod_mul_distrib, W, ← exp_sum, ← Finset.sum_neg_distrib]
  have rat (i) : (I * ξ i) ^ 2 / (4 * c i) = -((4 * c i)⁻¹ * ↑(ξ i ^ 2)) := by
    rw [mul_pow, I_sq, neg_one_mul, neg_div, ofReal_pow, div_eq_inv_mul]
  simp_rw [rat]

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {a : (ι → ℝ) → E} {ξ : Ω → ι → ℝ} {b : Ω → E}

private theorem W_exchange [SFinite μ] [CompleteSpace E]
    (hξ : Measurable ξ) (hb : Integrable b μ)
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ)
    {c : ι → ℂ} (hc : ∀ i, 0 < (c i).re) :
    (∫ x, W c x • a x) =
      (∏ i, (π / c i) ^ (1 / 2 : ℂ)) • ∫ ω, W (fun i => (4 * c i)⁻¹) (ξ ω) • b ω ∂μ := by
  simp_rw [repr, ← MeasureTheory.integral_smul, smul_smul]
  rw [integral_integral_swap]
  · simp_rw [integral_smul_const, W_ft hc]
  · have ciscont : Continuous cis :=
      continuous_exp.comp (continuous_const.mul continuous_ofReal)
    have cm : Measurable (fun p : (ι → ℝ) × Ω => W c p.1 * cis (ξ p.2 ⬝ᵥ p.1)) :=
      ((W_cont c).measurable.comp measurable_fst).mul
        ((ciscont.comp (continuous_snd.dotProduct continuous_fst)).measurable.comp
          (measurable_fst.prodMk (hξ.comp measurable_snd)))
    refine ((W_int hc).norm.mul_prod hb.norm).mono'
      (cm.aestronglyMeasurable.smul hb.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p => ?_)
    have cn : ‖cis (ξ p.2 ⬝ᵥ p.1)‖ = 1 := by simp [cis, norm_exp]
    unfold Function.uncurry
    rw [norm_smul, norm_mul, cn, mul_one]

omit [IsScalarTower ℝ ℂ E] in
private theorem W_limit (hξ : Measurable ξ) (hb : Integrable b μ)
    (c : ℝ → ι → ℂ) (hc : ∀ i, ContinuousAt (fun t => c t i) 1)
    (hp : ∀ t < 1, ∀ i, 0 < (c t i).re) :
    Tendsto (fun t => ∫ ω, W (c t) (ξ ω) • b ω ∂μ) (𝓝[<] 1)
      (𝓝 (∫ ω, W (c 1) (ξ ω) • b ω ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖b ω‖)
    (Eventually.of_forall fun t => (((W_cont _).measurable.comp hξ).aestronglyMeasurable).smul
      hb.aestronglyMeasurable) ?_ hb.norm (Eventually.of_forall fun ω => ?_)
  · exact eventually_nhdsWithin_of_forall fun t ht => Eventually.of_forall fun _ =>
      (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (W_bound (hp t ht) _))
  · exact ((W_contAt hc (ξ ω)).smul continuousAt_const).continuousWithinAt

private theorem dual_pos {b : ℂ} (h : 0 < b.re) : 0 < (4 * b)⁻¹.re := by
  have h' : 0 < (4 * b).re := by
    rw [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    exact mul_pos (by norm_num) h
  rw [inv_re]
  exact div_pos h' (normSq_pos.mpr (ne_zero_of_re_pos h'))

private def dual (c : ι → ℂ) : ι → ℂ := fun i => (4 * c i)⁻¹

private def damp (K : ℝ) (d : ι → ℝ) (t : ℝ) : ι → ℂ := fun i => B K (d i) t
private def factor (d : ι → ℝ) (t : ℝ) : ℂ := ∏ i, exp (-log (z (d i) t) / 2)

private theorem factor_cont (hd : ∀ i, d i ≠ 0) : ContinuousAt (factor d) 1 := by
  have hl (i) : ContinuousAt (fun t => log (z (d i) t)) 1 :=
    (hasDerivAt_log (z_slit (hd i) le_rfl)).continuousAt.comp (z_deriv _ _).continuousAt
  exact tendsto_finsetProd _ fun i _ => continuous_exp.continuousAt.comp ((hl i).neg.div_const _)

private theorem damp_endpoint [SFinite μ] [CompleteSpace E]
    (hξ : Measurable ξ) (hb : Integrable b μ) (ha : Integrable a)
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ)
    (hK : 0 < K) (hd : ∀ i, d i ≠ 0) :
    (↑(weight ι K) : ℂ) • (∫ x, W (damp K d 1) x • a x) =
      factor d 1 • ∫ ω, W (dual (damp K d 1)) (ξ ω) • b ω ∂μ := by
  let c := damp K d
  have hc (i) : ContinuousAt (fun t => c t i) 1 :=
    continuousAt_const.mul (z_deriv _ _).continuousAt
  have hp (t) (ht : t < 1) (i) : 0 < (c t i).re := B_pos hK ht _
  have hn (i) : c 1 i ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (half_pos hK).ne') (z_ne (hd i) le_rfl)
  have hv (i) : ContinuousAt (fun t => dual (c t) i) 1 :=
    (continuousAt_const.mul (hc i)).inv₀ (mul_ne_zero (by norm_num) (hn i))
  refine tendsto_nhds_unique
    (tendsto_const_nhds.smul (W_limit measurable_id ha c hc hp))
    (((factor_cont hd).continuousWithinAt.tendsto.smul
      (W_limit hξ hb _ hv (fun t ht i => dual_pos (hp t ht i)))).congr' ?_)
  refine eventually_nhdsWithin_of_forall fun t ht => ?_
  symm
  dsimp only [id]
  rw [W_exchange hξ hb repr (hp t ht), smul_smul]
  have e : (↑(weight ι K) : ℂ) * (∏ i, (π / c t i) ^ (1 / 2 : ℂ)) = factor d t := by
    rw [weight, ofReal_pow, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => prefactor hK ht _)
  rw [e]
  rfl

end

private theorem W_eval (h : DiagBy H U d) (K : ℝ) (x : ι → ℝ) :
    W (damp K d 1) x = cis (K * quad H (U *ᵥ x)) := by
  have dot :
      U *ᵥ x ⬝ᵥ H *ᵥ U *ᵥ x = ∑ i, d i * x i ^ 2 := by
    rw [mulVec_mulVec, h.diag, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, h.orth, one_mulVec]
    unfold dotProduct
    exact Finset.sum_congr rfl (fun i _ => by rw [mulVec_diagonal, ← mul_assoc,
      mul_comm _ (d i), mul_assoc, sq])
  rw [W, cis, quad, dot, Finset.sum_div, Finset.mul_sum, ofReal_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine congrArg exp (Finset.sum_congr rfl fun i _ => ?_)
  rw [damp, B, z_one, m]
  push_cast
  ring

private theorem dual_eval (h : DiagBy H U d) (K : ℝ) (ξ : ι → ℝ) :
    W (dual (damp K d 1)) (Uᵀ *ᵥ ξ) = cis (-quad H⁻¹ ξ / K) := by
  have eq : dual (damp K d 1) = damp (-K⁻¹) (fun i => (d i)⁻¹) 1 := by
    funext i
    simp only [dual, damp, B, z_one, m, mul_inv, inv_neg, inv_I]
    push_cast
    rw [inv_div]
    ring
  rw [eq, W_eval h.inv, mulVec_mulVec, mul_eq_one_comm.mp h.orth, one_mulVec,
    neg_mul, neg_div, inv_mul_eq_div]

omit [DecidableEq ι] in
private theorem meas_mul (U : Matrix ι ι ℝ) : Measurable (U *ᵥ ·) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

private theorem preserving (o : Uᵀ * U = 1) : MeasurePreserving (U *ᵥ ·) volume volume := by
  refine ⟨meas_mul _, ?_⟩
  have e : U.det ^ 2 = 1 := by rw [sq]; nth_rw 1 [← det_transpose]; rw [← det_mul, o, det_one]
  have h : |U.det| = 1 := by rw [← Real.sqrt_sq_eq_abs, e, Real.sqrt_one]
  have n : U.det ≠ 0 := abs_ne_zero.mp (h.symm ▸ one_ne_zero)
  exact (Real.map_matrix_volume_pi_eq_smul_volume_pi n).trans
    (by rw [abs_inv, h, inv_one, ENNReal.ofReal_one, one_smul])

end Regularize

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {a : (ι → ℝ) → E} {ξ : Ω → ι → ℝ} {b : Ω → E} {K : ℝ}

open Regularize in
/-- The exact stationary phase multiplier in Fourier form. Only integrability and
a Fourier representation (against any s-finite measure) are required. -/
theorem fresnel [SFinite μ] [CompleteSpace E]
    (g : Good H) (hK : 0 < K) (ha : Integrable a)
    (hξ : Measurable ξ) (hb : Integrable b μ)
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ) :
    weight ι K • (∫ x, cis (K * quad H x) • a x) =
      fre H • ∫ ω, cis (-quad H⁻¹ (ξ ω) / K) • b ω ∂μ := by
  obtain ⟨U, d, h⟩ := g.diag
  have mp := preserving h.orth
  have inv : Function.LeftInverse (Uᵀ *ᵥ ·) (U *ᵥ ·) := fun x => by
    show Uᵀ *ᵥ U *ᵥ x = x
    rw [mulVec_mulVec, h.orth, one_mulVec]
  have me := mp.measurable.measurableEmbedding inv.injective
  have ha' : Integrable (fun x => a (U *ᵥ x)) := (mp.integrable_comp_emb me).mpr ha
  have hξ' : Measurable (fun ω => Uᵀ *ᵥ ξ ω) := (meas_mul _).comp hξ
  have repr' (x) :
      a (U *ᵥ x) = ∫ ω, cis (Uᵀ *ᵥ ξ ω ⬝ᵥ x) • b ω ∂μ := by
    simp_rw [mulVec_transpose, ← dotProduct_mulVec]
    exact repr _
  have e := damp_endpoint hξ' hb ha' repr' hK h.nz
  simp_rw [W_eval h, dual_eval h, factor, z_one] at e
  rw [← mp.integral_comp me, h.fre_eq, ← IsScalarTower.algebraMap_smul (A := ℂ)]
  exact e

/-! ## Wick expansion -/

private def term (n : ℕ) (x : ℝ) : ℂ := (I * x) ^ n / n.factorial

private def remC (n : ℕ) (x : ℝ) : ℂ := cis x - ∑ j ∈ Finset.range n, term j x

private theorem remC_zero (n : ℕ) : remC (n + 1) 0 = 0 := by
  rw [remC, Finset.sum_range_succ']
  simp [term, cis]

private theorem term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (term (n + 1)) (I * term n x) x := by
  have h : HasDerivAt (fun y : ℝ => I * y) I x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp.const_mul I)
  convert! (h.pow (n + 1)).div_const ((n + 1).factorial : ℂ) using 1
  rw [term, Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have nn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_assoc _ _ I, mul_div_mul_left _ _ nn, mul_comm _ I, mul_div_assoc]

private theorem cis_deriv (x : ℝ) : HasDerivAt cis (I * cis x) x := by
  rw [mul_comm]
  unfold cis
  simpa using (((hasDerivAt_id' x).ofReal_comp.const_mul I).cexp)

private theorem cis_cont : Continuous cis :=
  continuous_exp.comp (continuous_const.mul continuous_ofReal)

private theorem remC_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (remC (n + 1)) (I * remC n x) x := by
  have dc := cis_deriv x
  have ht (y : ℝ) : term 0 y = 1 := by simp [term]
  unfold remC
  simp_rw [Finset.sum_range_succ', ht, mul_sub, Finset.mul_sum]
  exact dc.sub ((HasDerivAt.fun_sum fun i _ => term_deriv i x).add_const _)

private theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, norm_exp]

private theorem remC_le (n : ℕ) (x : ℝ) : ‖remC n x‖ ≤ |x| ^ n := by
  induction n generalizing x with
  | zero => simp [remC, cis_norm]
  | succ n ih =>
    have s : Convex ℝ (Icc (-|x|) |x|) := convex_Icc _ _
    have z : (0 : ℝ) ∈ Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
    have hx : x ∈ Icc (-|x|) |x| := abs_le.mp le_rfl
    have b (y) (hy : y ∈ Icc (-|x|) |x|) : ‖I * remC n y‖ ≤ |x| ^ n := by
      rw [norm_mul, norm_I, one_mul]
      exact (ih y).trans (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) n)
    have mvt := s.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (remC_deriv n y).hasDerivWithinAt) b z hx
    rw [remC_zero, sub_zero, sub_zero] at mvt
    rw [pow_succ]
    exact mvt

/-- Absolute integrability with moments through order `n`. -/
structure Moment (μ : Measure Ω) (ξ : Ω → ι → ℝ) (b : Ω → E) (n : ℕ) : Prop where
  measurable : Measurable ξ
  ae : AEStronglyMeasurable b μ
  moment : Integrable (fun ω => (1 + ‖ξ ω‖) ^ n * ‖b ω‖) μ

/-! Fourier differentiation -/

variable {n : ℕ}

section
omit [DecidableEq ι] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℂ E] in
theorem Moment.integrable (h : Moment μ ξ b n) : Integrable b μ :=
  h.moment.mono' h.ae (Eventually.of_forall fun _ =>
    le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))

omit [NormedSpace ℂ E] in
theorem Moment.mono {k : ℕ} (h : Moment μ ξ b n) (le : k ≤ n) :
    Moment μ ξ b k := by
  refine ⟨h.measurable, h.ae, h.moment.mono' ?_ (Eventually.of_forall fun ω => ?_)⟩
  · exact ((measurable_const.add h.measurable.norm).pow_const k).aestronglyMeasurable.mul h.ae.norm
  · have bnd : 1 ≤ 1 + ‖ξ ω‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans bnd) _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bnd le) (norm_nonneg _)

private theorem Moment.twist (h : Moment μ ξ b n) {f : (ι → ℝ) → ℂ}
    (cf : Continuous f) (bf : ∀ y, ‖f y‖ ≤ 1) :
    Integrable (fun ω => f (ξ ω) • b ω) μ :=
  h.integrable.norm.mono'
    ((cf.measurable.comp h.measurable).aestronglyMeasurable.smul h.ae)
    (Eventually.of_forall fun _ =>
      (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (bf _)))

private theorem Moment.diff (h : Moment μ ξ b (n + 1)) (i : ι) :
    Moment μ ξ (fun ω => (I * ξ ω i) • b ω) n := by
  have cm := continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp h.measurable)
  have ae := ((measurable_const (a := I)).mul cm).aestronglyMeasurable.smul h.ae
  refine ⟨h.measurable, ae, h.moment.mono'
    (((measurable_const.add h.measurable.norm).pow_const n).aestronglyMeasurable.mul ae.norm)
    (Eventually.of_forall fun ω => ?_)⟩
  have p := pow_nonneg (add_nonneg zero_le_one (norm_nonneg (ξ ω))) n
  rw [Real.norm_of_nonneg (mul_nonneg p (norm_nonneg _)), norm_smul, norm_mul, norm_I, one_mul,
    norm_real, ← mul_assoc, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans
      (le_add_of_nonneg_left zero_le_one)) p)
    (norm_nonneg _)

private def dotL : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

private theorem dotL_apply (ξ x : ι → ℝ) : dotL ξ x = ξ ⬝ᵥ x := by
  simp only [dotL, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul, dotProduct]

end

private theorem moment_pd (h : Moment μ ξ b 1)
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ)
    (i : ι) (x : ι → ℝ) :
    pd i a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • (I * ξ ω i) • b ω ∂μ := by
  let F (y : ι → ℝ) (ω : Ω) := cis (dotL (ξ ω) y) • b ω
  let F' (y : ι → ℝ) (ω : Ω) :=
    (dotL (ξ ω)).smulRight ((I * cis (dotL (ξ ω) y)) • b ω)
  have cm (y : ι → ℝ) : Continuous (fun z => cis (dotL z y)) :=
    cis_cont.comp (dotL.continuous.clm_apply continuous_const)
  have hF y : Integrable (F y) μ :=
    h.twist (cm y) (fun _ => (cis_norm _).le)
  have ae : AEStronglyMeasurable (F' x) μ := by
    have c : Continuous (fun p : (ι → ℝ) × E =>
        (dotL p.1).smulRight ((I * cis (dotL p.1 x)) • p.2)) :=
      ((ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E).continuous.comp
        (dotL.continuous.comp continuous_fst)).clm_apply
        ((continuous_const.mul ((cm x).comp continuous_fst)).smul continuous_snd)
    have cc := c.comp_aestronglyMeasurable (h.measurable.aestronglyMeasurable.prodMk h.ae)
    exact cc
  let C (ω : Ω) := ‖dotL (ι := ι)‖ * ((1 + ‖ξ ω‖) ^ 1 * ‖b ω‖)
  have hC : Integrable C μ := h.moment.const_mul _
  have bd y ω : ‖F' y ω‖ ≤ C ω := by
    unfold F' C
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_mul, norm_I, cis_norm,
      one_mul, one_mul, pow_one, ← mul_assoc _ _ ‖b ω‖]
    exact mul_le_mul_of_nonneg_right
      (((dotL (ι := ι)).le_opNorm (ξ ω)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))) (norm_nonneg _)
  have int := hC.mono' ae (Eventually.of_forall (bd x))
  have hd : HasFDerivAt a (∫ ω, F' x ω ∂μ) x := by
    have ea : a = (fun y => ∫ ω, F y ω ∂μ) := by funext y; simp only [F, dotL_apply, repr]
    rw [ea]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
      (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) (hF x) ae
      (Eventually.of_forall fun ω y _ => bd y ω) hC
      (Eventually.of_forall fun ω y _ =>
        ((cis_deriv _).smul_const (b ω)).hasFDerivAt.comp y (dotL (ξ ω)).hasFDerivAt)
  rw [pd, hd.fderiv, ContinuousLinearMap.integral_apply int]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [F']
  rw [ContinuousLinearMap.smulRight_apply, dotL_apply, dotL_apply, dotProduct_single, mul_one,
    ← IsScalarTower.algebraMap_smul (A := ℂ), smul_smul, smul_smul,
    mul_comm I (cis _), mul_comm (algebraMap _ _ _), mul_assoc]
  rfl

private def sym (l : List ι) (y : ι → ℝ) : ℂ :=
  (l.map (fun i => I * y i)).prod

omit [Fintype ι] [DecidableEq ι] in
private theorem sym_cons (i : ι) (l : List ι) (y : ι → ℝ) :
    sym (i :: l) y = (I * y i) * sym l y := by rw [sym, sym, List.map_cons, List.prod_cons]

private theorem moment_pds (l : List ι) (n : ℕ) (h : Moment μ ξ b (n + l.length))
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ) :
    Moment μ ξ (fun ω => sym l (ξ ω) • b ω) n ∧
    ∀ x, pds l a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • sym l (ξ ω) • b ω ∂μ := by
  induction l generalizing n with
  | nil =>
    simp only [sym, List.map_nil, List.prod_nil, one_smul]
    exact ⟨h, repr⟩
  | cons i l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h
    obtain ⟨h', e⟩ := ih (n + 1) h
    simp_rw [pds_cons, sym_cons, mul_smul (_ * _)]
    exact ⟨h'.diff i, moment_pd (h'.mono (Nat.succ_pos _)) e i⟩

/-- Word of derivative indices in a Wick contraction (grouped: first then second
indices, rather than interleaved). -/
def slots (w : Fin n → ι × ι) : List ι :=
  List.ofFn (fun i => (w i).1) ++ List.ofFn (fun i => (w i).2)

omit [Fintype ι] [DecidableEq ι] in
theorem length_slots (w : Fin n → ι × ι) : (slots w).length = 2 * n := by
  rw [slots, List.length_append, List.length_ofFn, List.length_ofFn, two_mul]

/-- Scalar attached to a contraction. -/
def coeff (M : Matrix ι ι ℝ) (K : ℝ) (w : Fin n → ι × ι) : ℂ :=
  (∏ i, (I / (2 * K) * M (w i).1 (w i).2)) / n.factorial

/-- The order-`n` Wick term with inverse Hessian `M`, including the Taylor factor
`(I/(2K))^n/n!`, not including the Fresnel determinant factor. -/
def wick (M : Matrix ι ι ℝ) (K : ℝ) (n : ℕ) (a : (ι → ℝ) → E) : E :=
  ∑ w : Fin n → ι × ι, coeff M K w • pds (slots w) a 0

omit [IsScalarTower ℝ ℂ E] in
theorem wick_zero (M : Matrix ι ι ℝ) (K : ℝ) (a : (ι → ℝ) → E) :
    wick M K 0 a = a 0 := by simp [wick, coeff, slots]

omit [Fintype ι] [DecidableEq ι] in
private theorem sym_slots (w : Fin n → ι × ι) (y : ι → ℝ) :
    sym (slots w) y = ∏ i, ((I * y (w i).1) * (I * y (w i).2)) := by
  rw [slots, sym, List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn,
    List.prod_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
  rfl

omit [DecidableEq ι] in
private theorem coeff_sum (M : Matrix ι ι ℝ) (K : ℝ) (n : ℕ) (y : ι → ℝ) :
    (∑ w : Fin n → ι × ι, coeff M K w * sym (slots w) y) =
      term n (-quad M y / K) := by
  let f (i : ι × ι) := I / (2 * K) * M i.1 i.2 * ((I * y i.1) * (I * y i.2))
  have h : (∑ i, f i) = I * ↑(-quad M y / K) := by
    rw [quad, dotProduct, Fintype.sum_prod_type]
    simp only [mulVec, dotProduct, ofReal_div, ofReal_neg, ofReal_sum, ofReal_mul,
      ofReal_ofNat, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold f
    rw [mul_mul_mul_comm I _ I, I_mul_I]
    ring
  rw [term, ← h, ← Fin.prod_const, Fintype.prod_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [coeff, sym_slots, div_mul_eq_mul_div, ← Finset.prod_mul_distrib]

private theorem wick_eq (h : Moment μ ξ b (2 * n))
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ)
    (M : Matrix ι ι ℝ) (K : ℝ) :
    Integrable (fun ω => term n (-quad M (ξ ω) / K) • b ω) μ ∧
    wick M K n a = ∫ ω, term n (-quad M (ξ ω) / K) • b ω ∂μ := by
  let g (w : Fin n → ι × ι) (ω : Ω) := coeff M K w • sym (slots w) (ξ ω) • b ω
  have eq (ω) : term n (-quad M (ξ ω) / K) • b ω = ∑ w, g w ω := by
    simp only [← coeff_sum, Finset.sum_smul, mul_smul, g]
  have deriv (w : Fin n → ι × ι) :=
    moment_pds (slots w) 0 ((zero_add _).trans (length_slots w) ▸ h) repr
  have int w : Integrable (g w) μ := (deriv w).1.integrable.smul _
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun w _ => int w), ?_⟩
  rw [integral_finsetSum _ (fun w _ => int w), wick]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [(deriv w).2, ← MeasureTheory.integral_smul]
  simp only [dotProduct_zero, cis, ofReal_zero, mul_zero, exp_zero, one_smul, g]

/-- Difference between the true normalized integral and `n` Wick terms. -/
def error (H : Matrix ι ι ℝ) (K : ℝ) (n : ℕ) (a : (ι → ℝ) → E) : E :=
  weight ι K • (∫ x, cis (K * quad H x) • a x)
    - fre H • ∑ j ∈ Finset.range n, wick H⁻¹ K j a

/-- Bound on the remainder in the Wick expansion via the frequency-side moment:
supply any integrable upper bound. -/
theorem error_le [SFinite μ] [CompleteSpace E]
    (g : Good H) (hK : 0 < K) (ha : Integrable a) (h : Moment μ ξ b (2 * n))
    (repr : ∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ)
    {c : Ω → ℝ} (hc : Integrable c μ)
    (bd : ∀ ω, |quad H⁻¹ (ξ ω) / K| ^ n * ‖b ω‖ ≤ c ω) :
    ‖error H K n a‖ ≤ ‖fre H‖ * ∫ ω, c ω ∂μ := by
  rw [error, fresnel g hK ha h.measurable h.integrable repr, ← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have eq (j : ℕ) (hj : j ∈ Finset.range n) :=
    wick_eq (h.mono (Nat.mul_le_mul_left _ (Finset.mem_range.mp hj).le)) repr H⁻¹ K
  rw [Finset.sum_congr rfl (fun j hj => (eq j hj).2),
    ← integral_finsetSum _ (fun j hj => (eq j hj).1)]
  have ct : Continuous (fun y => cis (-quad H⁻¹ y / K)) :=
    cis_cont.comp ((((continuous_id.dotProduct
      (continuous_const.matrix_mulVec continuous_id)).div_const _).neg).div_const _)
  rw [← integral_sub (h.twist ct (fun _ => (cis_norm _).le))
    (integrable_finsetSum _ (fun j hj => (eq j hj).1))]
  refine norm_integral_le_of_norm_le hc (Eventually.of_forall fun ω => ?_)
  rw [← Finset.sum_smul, ← sub_smul, norm_smul]
  have q := remC_le n (-quad H⁻¹ (ξ ω) / K)
  rw [show |-quad H⁻¹ (ξ ω) / K| = |quad H⁻¹ (ξ ω) / K| by rw [neg_div, abs_neg]] at q
  exact (mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans (bd ω)

/-! ## Factored amplitudes

Use an absolute Fourier moment of order k normalized by a frequency radius. By
convexity we can **add** radii for products and pay for just one high moment at
a time, with no losses of the form `2^(k * number of factors)`.
-/

/-- Nonnegative integrable function and bound for its integral. -/
structure Bill (μ : Measure Ω) (f : Ω → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  integrable : Integrable f μ
  le : ∫ ω, f ω ∂μ ≤ A

namespace Bill

variable {f g : Ω → ℝ} {A B : ℝ}

theorem mono (h : Bill μ f A) (hAB : A ≤ B) : Bill μ f B :=
  ⟨h.nonneg, h.integrable, h.le.trans hAB⟩

theorem bound_nonneg (h : Bill μ f A) : 0 ≤ A :=
  (integral_nonneg h.nonneg).trans h.le

theorem of_le (h : Bill μ f A) (mg : AEStronglyMeasurable g μ)
    (ng : ∀ ω, 0 ≤ g ω) (bd : ∀ ω, g ω ≤ f ω) : Bill μ g A := by
  have gi := h.integrable.mono' mg
    (Eventually.of_forall fun ω => (Real.norm_of_nonneg (ng ω)).trans_le (bd ω))
  exact ⟨ng, gi, (integral_mono gi h.integrable bd).trans h.le⟩

theorem scale (h : Bill μ f A) {r : ℝ} (hr : 0 ≤ r) :
    Bill μ (fun ω => r * f ω) (r * A) := by
  refine ⟨fun ω => mul_nonneg hr (h.nonneg ω), h.integrable.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le hr

theorem add (h : Bill μ f A) (h' : Bill μ g B) :
    Bill μ (fun ω => f ω + g ω) (A + B) := by
  refine ⟨fun ω => add_nonneg (h.nonneg ω) (h'.nonneg ω), h.integrable.add h'.integrable, ?_⟩
  rw [integral_add h.integrable h'.integrable]
  exact add_le_add h.le h'.le

theorem prod {P : Type} [MeasurableSpace P] {ν : Measure P} [SFinite ν] [SFinite μ]
    {u : P → ℝ} (h : Bill μ f A) (h' : Bill ν u B) :
    Bill (μ.prod ν) (fun p => f p.1 * u p.2) (A * B) := by
  refine ⟨fun p => mul_nonneg (h.nonneg _) (h'.nonneg _), h.integrable.mul_prod h'.integrable, ?_⟩
  rw [integral_prod_mul]
  exact mul_le_mul h.le h'.le (integral_nonneg h'.nonneg) h.bound_nonneg

end Bill

/-- Existence of a Fourier representation with two moment bounds. -/
def Rep (k : ℕ) (r A R : ℝ) (a : (ι → ℝ) → E) : Prop :=
  0 < r ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (ξ : Ω → ι → ℝ) (b : Ω → E),
    SFinite μ ∧ Measurable ξ ∧ AEStronglyMeasurable b μ ∧
    (∀ x, a x = ∫ ω, cis (ξ ω ⬝ᵥ x) • b ω ∂μ) ∧
    Bill μ (fun ω => ‖b ω‖) A ∧
    Bill μ (fun ω => ((1 + ‖ξ ω‖) / r) ^ k * ‖b ω‖) (A * R)

omit [DecidableEq ι] in
theorem abs_quad_le (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    |quad M y| ≤ N ^ 2 * ‖M‖ * ‖y‖ ^ 2 := by
  have e : y ⬝ᵥ M *ᵥ y = ∑ i, ∑ j, y i * (M i j * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [quad, abs_div, abs_of_pos (zero_lt_two' ℝ), e]
  refine (half_le_self (abs_nonneg _)).trans ((Finset.abs_sum_le_sum_abs ..).trans ?_)
  have r : N ^ 2 * ‖M‖ * ‖y‖ ^ 2 = ∑ _i : ι, ∑ _j : ι, ‖y‖ * (‖M‖ * ‖y‖) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rarith
  rw [r]
  refine Finset.sum_le_sum (fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_mul (norm_le_pi_norm y i)
    (mul_le_mul M.norm_entry_le_entrywise_sup_norm (norm_le_pi_norm y j)
      (abs_nonneg _) (norm_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)

variable {k : ℕ} {r A R : ℝ}

theorem Rep.error_le [CompleteSpace E] (g : Good H) (hK : 0 < K)
    (ha : Integrable a) (h : Rep (2 * n) r A R a) :
    ‖error H K n a‖ ≤ ‖fre H‖ * ((N ^ 2 * ‖H⁻¹‖ / K) ^ n * (r ^ (2 * n) * (A * R))) := by
  obtain ⟨hr, Ω', mΩ, μ', ξ', b', sf, me, ae, eqn, _, bm⟩ := h
  have bill : Bill μ' (fun ω => (1 + ‖ξ' ω‖) ^ (2 * n) * ‖b' ω‖) (r ^ (2 * n) * (A * R)) := by
    have h' := bm.scale (pow_nonneg hr.le (2 * n))
    simp only [← mul_assoc (r ^ _), ← mul_pow, mul_div_cancel₀ _ hr.ne'] at h'
    rw [← mul_assoc _ A]
    exact h'
  have p : 0 ≤ N ^ 2 * ‖H⁻¹‖ / K :=
    div_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hK.le
  have bill' := bill.scale (pow_nonneg p n)
  refine (SP.error_le g hK ha ⟨me, ae, bill.integrable⟩ eqn bill'.integrable ?_).trans
    (mul_le_mul_of_nonneg_left bill'.le (norm_nonneg _))
  intro ω
  rw [← mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (norm_nonneg _)
  rw [abs_div, abs_of_pos hK, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((abs_quad_le ..).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
    (mul_nonneg (sq_nonneg _) (norm_nonneg _)))) hK.le

section Products
omit [DecidableEq ι] [IsScalarTower ℝ ℂ E]

private theorem pow_mix {s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : ℕ) (ξ η : ι → ℝ) :
    ((1 + ‖ξ + η‖) / (r + s)) ^ k ≤
      r / (r + s) * ((1 + ‖ξ‖) / r) ^ k + s / (r + s) * ((1 + ‖η‖) / s) ^ k := by
  have p := add_pos hr hs
  have cp (x : ι → ℝ) : 0 ≤ 1 + ‖x‖ := add_nonneg zero_le_one (norm_nonneg _)
  have eq (t x : ℝ) (ht : 0 < t) : t / (r + s) * (x / t) = x / (r + s) := by
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ ht.ne']
  refine le_trans ?_ ((convexOn_pow k).2
    (show (1 + ‖ξ‖) / r ∈ Ici 0 from div_nonneg (cp _) hr.le)
    (show (1 + ‖η‖) / s ∈ Ici 0 from div_nonneg (cp _) hs.le)
    (div_nonneg hr.le p.le) (div_nonneg hs.le p.le)
    (by rw [← add_div, div_self p.ne']))
  apply pow_le_pow_left₀ (div_nonneg (cp _) p.le)
  rw [smul_eq_mul, smul_eq_mul, eq _ _ hr, eq _ _ hs, ← add_div]
  apply div_le_div_of_nonneg_right _ p.le
  rarith [norm_add_le ξ η]

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {s B M : ℝ}

private theorem integral_bilin
    {P : Type} [MeasurableSpace P] {ν : Measure P} [SFinite ν] [SFinite μ]
    (L : E →L[ℂ] F →L[ℂ] G) (u : Ω → E) (v : P → F)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (h : Integrable (fun p => L (u p.1) (v p.2)) (μ.prod ν)) :
    (∫ p, L (u p.1) (v p.2) ∂(μ.prod ν)) =
      L (∫ ω, u ω ∂μ) (∫ ω, v ω ∂ν) := by
  rw [integral_prod _ h]
  have e (ω) := (L (u ω)).integral_comp_comm hv
  simp_rw [e]
  exact (L.flip _).integral_comp_comm hu

section
omit [CompleteSpace E] [NormedSpace ℝ E]

private theorem int_osc
    (ae : AEStronglyMeasurable b μ) (me : Measurable ξ)
    (h : Bill μ (fun ω => ‖b ω‖) A) (x : ι → ℝ) :
    Integrable (fun ω => cis (ξ ω ⬝ᵥ x) • b ω) μ := by
  have ct : Continuous (fun y => cis (y ⬝ᵥ x)) :=
    cis_cont.comp (continuous_id.dotProduct continuous_const)
  exact h.integrable.mono' ((ct.measurable.comp me).aestronglyMeasurable.smul ae)
    (Eventually.of_forall fun _ => by rw [norm_smul, cis_norm, one_mul])

end

/-- Stability of Fourier representations under products. -/
theorem Rep.bilin {f : (ι → ℝ) → F} (h : Rep k r A R a) (h' : Rep k s B R f)
    (L : E →L[ℂ] F →L[ℂ] G)
    (hM : 0 ≤ M) (bd : ∀ x y, ‖L x y‖ ≤ M * (‖x‖ * ‖y‖)) :
    Rep k (r + s) (M * (A * B)) R (fun x => L (a x) (f x)) := by
  obtain ⟨hr, X, mX, m, i, u, sf, me, ae, eqn, cu, du⟩ := h
  obtain ⟨hs, Y, mY, vmeas, j, v, sf', me', ae', eqn', cv, dv⟩ := h'
  let l (p : X × Y) := i p.1 + j p.2
  let w (p : X × Y) := L (u p.1) (v p.2)
  have hl : Measurable l := (me.comp measurable_fst).add (me'.comp measurable_snd)
  have hw : AEStronglyMeasurable w (m.prod vmeas) :=
    L.continuous₂.comp_aestronglyMeasurable (ae.comp_fst.prodMk ae'.comp_snd)
  have cw : Bill (m.prod vmeas) (fun p => ‖w p‖) (M * (A * B)) :=
    ((cu.prod cv).scale hM).of_le hw.norm (fun _ => norm_nonneg _) (fun _ => bd _ _)
  have pos := add_pos hr hs
  refine ⟨pos, X × Y, inferInstance, m.prod vmeas, l, w, inferInstance, hl, hw, ?_, cw, ?_⟩
  · intro x
    dsimp only
    rw [eqn, eqn']
    have eq : (fun p => cis (l p ⬝ᵥ x) • w p) =
        fun p => L (cis (i p.1 ⬝ᵥ x) • u p.1) (cis (j p.2 ⬝ᵥ x) • v p.2) := by
      funext p
      dsimp only [w, l]
      rw [map_smul L, _root_.smul_apply, map_smul, smul_smul,
        add_dotProduct, cis, ofReal_add, mul_add, exp_add]
      rfl
    rw [eq]
    exact (integral_bilin L _ _ (int_osc ae me cu x) (int_osc ae' me' cv x)
      (eq ▸ int_osc hw hl cw x)).symm
  · let α := r / (r + s)
    let β := s / (r + s)
    have cp : 0 ≤ α := div_nonneg hr.le pos.le
    have dp : 0 ≤ β := div_nonneg hs.le pos.le
    have ab : α + β = 1 := (add_div ..).symm.trans (div_self pos.ne')
    have e : M * (α * (A * R * B) + β * (A * (B * R))) = M * (A * B) * R := by
      rarith [ab * (M * A * B * R)]
    rw [← e]
    refine ((((du.prod cv).scale cp).add ((cu.prod dv).scale dp)).scale hM).of_le
      ((((measurable_const.add hl.norm).div_const _).pow_const k).aestronglyMeasurable.mul hw.norm)
      (fun _ => mul_nonneg
        (pow_nonneg (div_nonneg (add_nonneg zero_le_one (norm_nonneg _)) pos.le) _)
        (norm_nonneg _))
      (fun p => ?_)
    have nn := pow_nonneg (div_nonneg (add_nonneg zero_le_one (norm_nonneg (l p))) pos.le) k
    have mix := pow_mix hr hs k (i p.1) (j p.2)
    change _ ≤ α * _ + β * _ at mix
    refine (mul_le_mul mix (bd (u p.1) (v p.2)) (norm_nonneg _) (nn.trans mix)).trans ?_
    rarith

end Products

section
omit [DecidableEq ι] [IsScalarTower ℝ ℂ E]

theorem Rep.const [CompleteSpace E] (k : ℕ) (c : E) {A R : ℝ}
    (h : ‖c‖ ≤ A) (h' : ‖c‖ ≤ A * R) :
    Rep k 1 A R (fun _ : ι → ℝ => c) := by
  refine ⟨zero_lt_one, Unit, inferInstance, Measure.dirac (), fun _ => 0, fun _ => c,
    inferInstance, measurable_const, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro x
    simp only [integral_dirac, zero_dotProduct, cis, ofReal_zero, mul_zero, exp_zero, one_smul]
  · exact ⟨fun _ => norm_nonneg _, integrable_const _, by rwa [integral_dirac]⟩
  · simp only [norm_zero, add_zero, div_one, one_pow, one_mul]
    exact ⟨fun _ => norm_nonneg _, integrable_const _, by rwa [integral_dirac]⟩

theorem Rep.mono {A' R' : ℝ} (h : Rep k r A R a) (hA : A ≤ A') (hR : A * R ≤ A' * R') :
    Rep k r A' R' a := by
  obtain ⟨hr, X, mx, m, i, u, sf, me, ae, eqn, c, d⟩ := h
  exact ⟨hr, X, mx, m, i, u, sf, me, ae, eqn, c.mono hA, d.mono hR⟩

theorem Rep.pull {τ : Type} [Fintype τ] (h : Rep k r A R a)
    (P : Matrix ι τ ℝ) {C : ℝ} (hC : 1 ≤ C) (bd : N * ‖P‖ ≤ C) :
    Rep k (r * C) A R (fun x => a (P *ᵥ x)) := by
  have cpos := zero_lt_one.trans_le hC
  obtain ⟨hr, X, mx, m, i, u, sf, me, ae, eqn, c, d⟩ := h
  let j := fun x => i x ᵥ* P
  have mj : Measurable j :=
    (continuous_id.matrix_vecMul continuous_const).measurable.comp me
  refine ⟨mul_pos hr cpos, X, mx, m, j, u, sf, mj, ae, ?_, c, d.of_le
    ((((measurable_const.add mj.norm).div_const _).pow_const k).aestronglyMeasurable.mul ae.norm)
    (fun x => mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)) (fun x => ?_)⟩
  · intro x
    simp_rw [eqn, dotProduct_mulVec]
    rfl
  · have b : ‖j x‖ ≤ C * ‖i x‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro l
      refine (norm_sum_le _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right bd (norm_nonneg (i x))))
      rw [mul_assoc, mul_comm ‖P‖, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun p _ => (norm_mul_le ..).trans
        (mul_le_mul (norm_le_pi_norm _ p) P.norm_entry_le_entrywise_sup_norm
          (norm_nonneg _) (norm_nonneg _)))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (norm_nonneg _)
    rw [mul_comm r C, ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ cpos).mpr ?_) hr.le
    rarith [b, hC]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP
