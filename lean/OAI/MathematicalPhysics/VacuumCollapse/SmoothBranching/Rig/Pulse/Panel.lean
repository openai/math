module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The gauge and reduced symbols for a pulse

We give the choice of gauge (`panel`), the reduced error `F` and its first two
orders `P` and `quad` (at end). Much of this file analyzes their principal symbols.

Flat TT crossing and polarization variation. We work in orthonormal frames
so TT can be identified with *spatial* transverse traceless tensors; the
elliptic gauge representative here already gives that realization on the nose.

* `symbol g Y m ξ` is the Fourier principal symbol when adding `m` to the metric
  (gauge terms held fixed).
* `Λ m ξ` is the version acting in frame slots with the standard TT pairing.
  Both have the sign of the coefficient of **minus** the second derivative.
* We differentiate the simple-pole inverse identity to obtain the TT transport
  coefficient and the polarization correction in an eikonal shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {x : E}

section Symbols
open SmoothBranching.Extensions

/-! ### With metric further perturbed while gauge remains fixed -/

/-- The model divergence symbol, before applying the covector weight. -/
def cSym (g : H) (Y ξ : X) : Mat 4 10 :=
  (2 : ℝ)⁻¹ • ((symGauge ξ)ᵀ * B g Y)

def symbol (g : H) (Y : X) (m : H) (ξ : X) : D :=
  EAlg.TT.symbol (g + m) ξ (cSym g Y ξ) (A g Y)

lemma cSym_mulVec (g : H) (Y ξ : X) (h : H) :
    cSym g Y ξ *ᵥ h = dualMat (B g Y *ᵥ h) *ᵥ ξ := by
  rw [cSym, smul_mulVec, ← mulVec_mulVec, transpose_symGauge_mulVec,
    inv_smul_smul₀ two_ne_zero]

lemma cSym_add (g : H) (Y ξ η : X) :
    cSym g Y (ξ + η) = cSym g Y ξ + cSym g Y η := by
  rw [cSym, symGauge_add, transpose_add, Matrix.add_mul, smul_add]; rfl

lemma cSym_smul (g : H) (Y : X) (a : ℝ) (ξ : X) :
    cSym g Y (a • ξ) = a • cSym g Y ξ := by
  rw [cSym, symGauge_smul, transpose_smul, Matrix.smul_mul, smul_comm]; rfl

lemma cSym_smul_pole (g : H) {a : ℝ} (ha : a ≠ 0) (Y ξ : X) :
    cSym g (a • Y) ξ = cSym g Y ξ := by rw [cSym, B_smul ha]; rfl

lemma quadChar_smul (g : H) (a : ℝ) (ξ : X) :
    quadChar g (a • ξ) = a^2 * quadChar g ξ := by
  rw [quadChar, mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]; rfl

lemma einSymbol_smul (g : H) (a : ℝ) (ξ : X) :
    einSymbol g (a • ξ) = a^2 • einSymbol g ξ := by
  rw [einSymbol, quadChar_smul, symGauge_smul, lorenz_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← sq, mul_smul, ← smul_sub]
  rfl

lemma symbol_smul (g : H) (Y : X) (m : H) (a : ℝ) (ξ : X) :
    symbol g Y m (a • ξ) = a^2 • symbol g Y m ξ := by
  rw [symbol, cSym_smul, EAlg.TT.symbol, einSymbol_smul, transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← sq, ← smul_add]
  rfl

lemma symbol_smul_pole (g : H) {a : ℝ} (ha : a ≠ 0) (Y : X) (m : H) (ξ : X) :
    symbol g (a • Y) m ξ = symbol g Y m ξ := by
  rw [symbol, cSym_smul_pole g ha, A_smul ha]; rfl

lemma symbol_sym {g : H} (Y : X) {m : H} (hg : (mat (g + m)).det ≠ 0)
    (ξ : X) : (symbol g Y m ξ).IsSymm := by
  rw [Matrix.IsSymm, symbol, EAlg.TT.transpose_symbol hg, (A_symm g Y).eq]

section

variable {g m : E → H} {Y ξ : E → X}

lemma cSym_cd (hg : ContDiffAt ℝ n g x) (hy : ContDiffAt ℝ n Y x)
    (hξ : ContDiffAt ℝ n ξ x) (hl : Lorentz (mat (g x))) (ht : bil (mat (g x)) (Y x) (Y x) < 0) :
    ContDiffAt ℝ n (fun y => cSym (g y) (Y y) (ξ y)) x :=
  (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul ((symGauge_cd hξ).matrix_transpose.matrix_mul
    (smooth_B hg hy hl ht))

lemma symbol_cd (hg : ContDiffAt ℝ n g x) (hy : ContDiffAt ℝ n Y x)
    (hm : ContDiffAt ℝ n m x) (hξ : ContDiffAt ℝ n ξ x)
    (hl : Lorentz (mat (g x))) (ht : bil (mat (g x)) (Y x) (Y x) < 0)
    (hd : (mat (g x + m x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => symbol (g y) (Y y) (m y) (ξ y)) x :=
  EAlg.TT.symbol_cd (hg.add hm) hξ (cSym_cd hg hy hξ hl ht) (smooth_A hg hy hl ht) hd

end

/-! ### Flat frame -/

def ray (w : V 3) : X := tx 1 w

def wick (w : V 3) : X := tx 1 (-w)

def cFlat (ξ : X) : Mat 4 10 := cSym mink e₀ ξ

def Λ (m : H) (ξ : X) : D := W⁻¹ * symbol mink e₀ m ξ

/-- Inverse numerator (residue on the characteristic). -/
def res (m : H) (ξ : X) : D :=
  EAlg.TT.residue (mink + m) ξ (cFlat ξ) 1 * W

lemma lorentz_mink : Lorentz (mat mink) :=
  mat_mink.symm ▸ lorentz_eta _

lemma det_mink : (mat mink).det ≠ 0 := lorentz_mink.det_ne

lemma det_mink_add_zero : (mat (mink + 0)).det ≠ 0 :=
  (add_zero mink).symm ▸ det_mink

lemma time_mink : bil (mat mink) e₀ e₀ < 0 :=
  bil_mink_time.symm ▸ neg_one_lt_zero

variable {w : V 3}

lemma det_W : W.det ≠ 0 :=
  ((isUnit_iff_isUnit_det W).mp W_pos.isUnit).ne_zero

lemma wick_ne_zero (w : V 3) : wick w ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0)

lemma ray_ne_zero (w : V 3) : ray w ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0)

lemma eta_wick (w : V 3) : eta 4 *ᵥ wick w = -ray w := by
  funext i
  rw [eta_mulVec_apply]
  cases i using Fin.cases
  · rfl
  · simp [wick, ray]

lemma mink_wick (w : V 3) : (mat mink)⁻¹ *ᵥ wick w = -ray w := by
  rw [mat_mink, inv_eta, eta_wick]

lemma wick_ray (hw : w ⬝ᵥ w = 1) : wick w ⬝ᵥ ray w = 0 := by
  rw [wick, ray, tx_dot, mul_one, neg_dotProduct, hw, add_neg_cancel]

lemma wick_dot (hw : w ⬝ᵥ w = 1) : wick w ⬝ᵥ wick w = 2 := by
  rw [wick, tx_dot, mul_one, neg_dotProduct, dotProduct_neg, neg_neg, hw, one_add_one_eq_two]

lemma quad_wick (hw : w ⬝ᵥ w = 1) : quadChar mink (wick w) = 0 := by
  rw [quadChar, mink_wick, dotProduct_neg, wick_ray hw, neg_zero]

lemma cFlat_eq (ξ : X) :
    cFlat ξ = (2 : ℝ)⁻¹ • ((symGauge ξ)ᵀ * W) := by
  rw [cFlat, cSym, B_mink]

variable {ξ : X} {m : H}

lemma cFlat_mulVec (ξ : X) (h : H) : cFlat ξ *ᵥ h = mat h *ᵥ ξ := by
  rw [cFlat, cSym_mulVec, B_mink, dualMat_W]

lemma cFlat_add (ξ η : X) : cFlat (ξ + η) = cFlat ξ + cFlat η :=
  cSym_add ..

lemma cFlat_smul (a : ℝ) (ξ : X) : cFlat (a • ξ) = a • cFlat ξ :=
  cSym_smul ..

lemma cFlat_det (hξ : ξ ≠ 0) : (cFlat ξ * symGauge ξ).det ≠ 0 := by
  apply EAlg.det_ne
  intro v hv
  apply symGauge_inj hξ
  rw [mulVec_zero]
  by_contra h
  apply (W_pos.dotProduct_mulVec_pos h).ne'
  rw [cFlat_eq, Matrix.smul_mul, smul_mulVec, smul_eq_zero_iff_right
    (inv_ne_zero two_ne_zero), ← mulVec_mulVec, ← mulVec_mulVec] at hv
  rw [star_trivial, mv_dot, hv, dotProduct_zero]

lemma W_Λ (m : H) (ξ : X) : W * Λ m ξ = symbol mink e₀ m ξ := by
  rw [Λ, ← mul_assoc, mul_inv_mat det_W, one_mul]

lemma Λ_smul (m : H) (a : ℝ) (ξ : X) : Λ m (a • ξ) = a^2 • Λ m ξ := by
  rw [Λ, symbol_smul, Matrix.mul_smul]; rfl

lemma transpose_Λ_W (hm : (mat (mink + m)).det ≠ 0) (ξ : X) :
    (Λ m ξ)ᵀ * W = W * Λ m ξ := by
  calc
    _ = (W * Λ m ξ)ᵀ := by rw [transpose_mul, transpose_W]
    _ = _ := by rw [W_Λ, (symbol_sym e₀ hm ξ).eq]

lemma W_Λ' (m : H) (ξ : X) :
    W * Λ m ξ = EAlg.TT.symbol (mink + m) ξ (cFlat ξ) 1 := by
  rw [W_Λ, symbol, A_mink]; rfl

lemma res_Λ (hm : (mat (mink + m)).det ≠ 0) (hξ : ξ ≠ 0) :
    res m ξ * Λ m ξ = quadChar (mink + m) ξ • (1 : D) := by
  rw [res, mul_assoc, W_Λ']
  exact EAlg.TT.residue_symbol hm (cFlat_det hξ) (by rw [det_one]; exact one_ne_zero)

lemma Λ_res (hm : (mat (mink + m)).det ≠ 0) (hξ : ξ ≠ 0) :
    Λ m ξ * res m ξ = quadChar (mink + m) ξ • (1 : D) := by
  apply W_pos.isUnit.mul_left_cancel
  rw [← mul_assoc, W_Λ', res, ← mul_assoc, EAlg.TT.symbol_residue hm (cFlat_det hξ)
    (by rw [det_one]; exact one_ne_zero), Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

lemma transpose_res_W (hm : (mat (mink + m)).det ≠ 0) (ξ : X) :
    (res m ξ)ᵀ * W = W * res m ξ := by
  rw [res, transpose_mul, transpose_W, EAlg.TT.transpose_residue hm, transpose_one, mul_assoc]

-- Homogeneity even at characteristic ξ via residue formula

lemma gaugeFix_smul {a : ℝ} (ha : a ≠ 0) (ξ : X) :
    EAlg.TT.gaugeFix (a • ξ) (cFlat (a • ξ)) =
      a⁻¹ • EAlg.TT.gaugeFix ξ (cFlat ξ) := by
  rw [cFlat_smul, EAlg.TT.gaugeFix, symGauge_smul]
  rw [Matrix.mul_smul, mat_inv_real_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_inv_smul₀ ha, mat_inv_real_smul, Matrix.mul_smul]
  rfl

lemma res_smul (m : H) {a : ℝ} (ha : a ≠ 0) (ξ : X) :
    res m (a • ξ) = res m ξ := by
  have h : EAlg.TT.proj (a • ξ) (cFlat (a • ξ)) = EAlg.TT.proj ξ (cFlat ξ) := by
    rw [EAlg.TT.proj, gaugeFix_smul ha, cFlat_smul, Matrix.smul_mul, Matrix.mul_smul,
      inv_smul_smul₀ ha]
    rfl
  rw [res, EAlg.TT.residue, h, gaugeFix_smul ha, quadChar_smul, transpose_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul a⁻¹, ← sq,
    inv_pow, mul_comm (a ^ 2), mul_smul, smul_inv_smul₀ (pow_ne_zero 2 ha)]
  rfl

lemma c_res (hξ : ξ ≠ 0) (m : H) :
    cFlat ξ * res m ξ =
      quadChar (mink + m) ξ • ((EAlg.TT.gaugeFix ξ (cFlat ξ))ᵀ * W) := by
  rw [res, ← Matrix.mul_assoc, EAlg.TT.residue, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, EAlg.TT.c_proj (cFlat_det hξ),
    Matrix.zero_mul, Matrix.zero_mul, zero_add, inv_one, Matrix.mul_one,
    ← Matrix.mul_assoc, EAlg.TT.right_inv (cFlat_det hξ), Matrix.one_mul,
    Matrix.smul_mul]

section

variable {w : E → V 3} {ξ : E → X} {m : E → H}

lemma ray_cd (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => ray (w y)) x :=
  contDiffAt_const.tx hw

lemma wick_cd (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => wick (w y)) x :=
  contDiffAt_const.tx hw.neg

lemma cFlat_cd (hξ : ContDiffAt ℝ n ξ x) :
    ContDiffAt ℝ n (fun y => cFlat (ξ y)) x :=
  cSym_cd contDiffAt_const contDiffAt_const hξ lorentz_mink time_mink

lemma Λ_cd (hm : ContDiffAt ℝ n m x) (hξ : ContDiffAt ℝ n ξ x)
    (hd : (mat (mink + m x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => Λ (m y) (ξ y)) x := by
  unfold Λ
  exact contDiffAt_const.matrix_mul
    (symbol_cd contDiffAt_const contDiffAt_const hm hξ lorentz_mink time_mink hd)

lemma res_cd (hm : ContDiffAt ℝ n m x) (hξ : ContDiffAt ℝ n ξ x)
    (hd : (mat (mink + m x)).det ≠ 0) (hne : ξ x ≠ 0) :
    ContDiffAt ℝ n (fun y => res (m y) (ξ y)) x := by
  unfold res
  refine ContDiffAt.matrix_mul ?_ contDiffAt_const
  exact EAlg.TT.residue_cd (contDiffAt_const.add hm) hξ (cFlat_cd hξ) contDiffAt_const hd
    (cFlat_det hne) (by rw [det_one]; exact one_ne_zero)

end

/-! ### At a standard null covector -/

variable {h : H}

lemma ray_split (w : V 3) : ray w = e₀ + tx 0 w := by
  rw [e₀, ← tx_add, zero_add, add_zero]; rfl

lemma wick_split (w : V 3) : wick w = e₀ - tx 0 w := by
  rw [e₀, ← tx_sub, zero_sub, sub_zero]; rfl

lemma mul_eta_time (ht : mat h *ᵥ e₀ = 0) : mat h * eta 4 = mat h := by
  rw [e₀_single, mulVec_single_one] at ht
  ext i j
  rw [eta, mul_diagonal]
  by_cases hj : j = 0
  · subst j
    rw [show mat h i 0 = 0 from congrFun ht i, zero_mul]
  · rw [ite_eq_right _, mul_one]
    exact fun h => hj (Fin.ext h)

lemma eta_mul_time (ht : mat h *ᵥ e₀ = 0) : eta 4 * mat h = mat h := by
  have a := congrArg Matrix.transpose (mul_eta_time ht)
  rwa [transpose_mul, (isSymm_mat h).eq, (isSymm_eta _).eq] at a

lemma tr_mink (ht : mat h *ᵥ e₀ = 0) : tr mink h = (mat h).trace := by
  rw [tr_trace, mat_mink, inv_eta, eta_mul_time ht]

namespace TT
variable (ht : TT w h)
include ht

lemma ray : mat h *ᵥ Pulse.ray w = 0 := by
  rw [ray_split, mulVec_add, ht.time, ht.normal, add_zero]

lemma wick : mat h *ᵥ Pulse.wick w = 0 := by
  rw [wick_split, mulVec_sub, ht.time, ht.normal, sub_zero]

lemma tr : EAlg.tr mink h = 0 := by
  rw [tr_mink ht.time, ht.trace]

lemma rev : EAlg.rev mink h = h := by
  rw [EAlg.rev, ht.tr, zero_div, zero_smul, sub_zero]

lemma dewitt : EAlg.dewitt mink *ᵥ h = (2 : ℝ)⁻¹ • (W *ᵥ h) := by
  rw [dewitt_mulVec, ht.rev, raise_mulVec, mat_mink, inv_eta, eta_mul_time ht.time,
    mul_eta_time ht.time, show dvol mink = 1 from μ_mink, one_smul, W_mulVec]

lemma c_zero : cFlat (Pulse.wick w) *ᵥ h = 0 :=
  (cFlat_mulVec ..).trans ht.wick

lemma lorenz_zero : lorenz mink (Pulse.wick w) *ᵥ h = 0 := by
  rw [lorenz_mulVec, ht.rev, mink_wick, mulVec_neg, ht.ray, neg_zero]

end TT

lemma tt_of_c_lorenz (hc : cFlat (wick w) *ᵥ h = 0)
    (hl : lorenz mink (wick w) *ᵥ h = 0) : TT w h := by
  rw [cFlat_mulVec] at hc
  rw [lorenz_formula det_mink, mink_wick, sub_eq_zero] at hl
  have a := congrArg (dotProduct (wick w)) hl
  rw [dot_mv, (isSymm_mat h).eq, hc, zero_dotProduct, dotProduct_smul,
    smul_eq_mul] at a
  have htr : tr mink h = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp a.symm).resolve_right
      (mt dotProduct_self_eq_zero.mp (wick_ne_zero _)))).resolve_right two_ne_zero
  rw [htr, zero_div, zero_smul, mulVec_neg, neg_eq_zero, ray_split, mulVec_add] at hl
  rw [wick_split, mulVec_sub, sub_eq_zero] at hc
  rw [← hc, ← two_smul ℝ] at hl
  have ht := (smul_eq_zero_iff_right two_ne_zero).mp hl
  exact ⟨ht, hc.symm.trans ht, (tr_mink ht).symm.trans htr⟩

lemma Λ_kernel (hw : w ⬝ᵥ w = 1) :
    Λ 0 (wick w) *ᵥ h = 0 ↔ TT w h := by
  rw [← (mv_inj det_W).eq_iff, mulVec_zero, mulVec_mulVec, W_Λ', add_zero,
    EAlg.TT.kernel det_mink (cFlat_det (wick_ne_zero w))
      (by rw [det_one]; exact one_ne_zero) (quad_wick hw)]
  exact ⟨fun p => tt_of_c_lorenz p.1 p.2, fun p => ⟨p.c_zero, p.lorenz_zero⟩⟩

lemma Λ_tt (hw : w ⬝ᵥ w = 1) : Λ 0 (wick w) * tt w = 0 := by
  refine ext_mulVec fun h => ?_
  rw [zero_mulVec, ← mulVec_mulVec, Λ_kernel hw]
  exact tt_TT hw h

lemma c_tt (hw : w ⬝ᵥ w = 1) : cFlat (wick w) * tt w = 0 := by
  refine ext_mulVec fun h => ?_
  rw [zero_mulVec, ← mulVec_mulVec]
  exact (tt_TT hw h).c_zero

lemma tt_Λ (hw : w ⬝ᵥ w = 1) : tt w * Λ 0 (wick w) = 0 := by
  apply W_pos.isUnit.mul_left_cancel
  rw [← mul_assoc, ← transpose_tt_W, mul_assoc, ← transpose_Λ_W det_mink_add_zero,
    ← mul_assoc, ← transpose_mul, Λ_tt hw, transpose_zero, Matrix.zero_mul, Matrix.mul_zero]

lemma TT.res_tt (ht : TT w h) (hw : w ⬝ᵥ w = 1) :
    res 0 (Pulse.wick w) *ᵥ h = (2 : ℝ) • h := by
  have hz := (Λ_kernel hw).mpr ht
  replace hz := congrArg W.mulVec hz
  rw [mulVec_zero, mulVec_mulVec, W_Λ', add_zero] at hz
  have a := EAlg.TT.residue_dewitt_kernel det_mink (cFlat_det (wick_ne_zero w))
    (by rw [det_one]; exact one_ne_zero) (quad_wick hw) hz
  replace a := congrArg ((2 : ℝ) • ·) a
  rw [ht.dewitt, mulVec_smul, smul_inv_smul₀ two_ne_zero] at a
  rw [res, add_zero, ← mulVec_mulVec, a]

lemma res_wick (hw : w ⬝ᵥ w = 1) :
    res 0 (wick w) = (2 : ℝ) • tt w := by
  have hl : tt w * res 0 (wick w) = res 0 (wick w) := by
    refine ext_mulVec fun h => ?_
    rw [← mulVec_mulVec]
    apply TT.tt_eq
    rw [← Λ_kernel hw, mulVec_mulVec, Λ_res det_mink_add_zero (wick_ne_zero w),
      add_zero, quad_wick hw, zero_smul, zero_mulVec]
  have hr : res 0 (wick w) * tt w = res 0 (wick w) := by
    apply W_pos.isUnit.mul_left_cancel
    rw [← mul_assoc, ← transpose_res_W det_mink_add_zero,
      mul_assoc, ← transpose_tt_W, ← mul_assoc, ← transpose_mul, hl]
  rw [← hr]
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec, smul_mulVec]
  exact (tt_TT hw h).res_tt hw

/-- Inverse on the complementary block -/
def uncross (w : V 3) : D := (Λ 0 (wick w) + tt w)⁻¹ - tt w

lemma det_cross (hw : w ⬝ᵥ w = 1) : (Λ 0 (wick w) + tt w).det ≠ 0 := by
  apply EAlg.det_ne
  intro h hz
  rw [add_mulVec] at hz
  have hp := congrArg (tt w).mulVec hz
  rw [mulVec_add, mulVec_mulVec, tt_Λ hw, zero_mulVec, zero_add, mulVec_mulVec,
    tt_idem hw, mulVec_zero] at hp
  rw [hp, add_zero, Λ_kernel hw] at hz
  exact hz.tt_eq.symm.trans hp

lemma uncross_tt (hw : w ⬝ᵥ w = 1) : uncross w * tt w = 0 := by
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (det_cross hw))).mul_left_cancel
  rw [uncross, ← mul_assoc, Matrix.mul_sub, mul_inv_mat (det_cross hw),
    Matrix.add_mul, Λ_tt hw, zero_add, tt_idem hw, Matrix.sub_mul, one_mul, tt_idem hw,
    sub_self, Matrix.mul_zero]

lemma tt_uncross (hw : w ⬝ᵥ w = 1) : tt w * uncross w = 0 := by
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (det_cross hw))).mul_right_cancel
  rw [uncross, mul_assoc, Matrix.sub_mul, inv_mul_mat (det_cross hw),
    Matrix.mul_add, tt_Λ hw, zero_add, tt_idem hw, Matrix.mul_sub, mul_one, tt_idem hw,
    sub_self, Matrix.zero_mul]

lemma Λ_uncross (hw : w ⬝ᵥ w = 1) :
    Λ 0 (wick w) * uncross w = 1 - tt w := by
  rw [← add_zero (Λ _ _ * _), ← tt_uncross hw, ← Matrix.add_mul, uncross,
    Matrix.mul_sub, mul_inv_mat (det_cross hw), Matrix.add_mul, Λ_tt hw, zero_add, tt_idem hw]

lemma uncross_Λ (hw : w ⬝ᵥ w = 1) :
    uncross w * Λ 0 (wick w) = 1 - tt w := by
  rw [← add_zero (uncross _ * _), ← uncross_tt hw, ← Matrix.mul_add, uncross,
    Matrix.sub_mul, inv_mul_mat (det_cross hw), Matrix.mul_add, tt_Λ hw, zero_add, tt_idem hw]

lemma uncross_cd {w : E → V 3} (hw : ContDiffAt ℝ n w x) (h : w x ⬝ᵥ w x = 1) :
    ContDiffAt ℝ n (fun y => uncross (w y)) x :=
  let ht : ContDiffAt ℝ n (fun y => tt (w y)) x := smooth_tt hw
  (((Λ_cd contDiffAt_const (wick_cd hw) det_mink_add_zero).add ht).matrix_inv
    (det_cross h)).sub ht

/-! ### First variation of the residue formula -/

def δΛ (w : V 3) : H × X →L[ℝ] D :=
  fderiv ℝ (Function.uncurry Λ) (0, wick w)

def δres (w : V 3) : H × X →L[ℝ] D :=
  fderiv ℝ (Function.uncurry res) (0, wick w)

lemma Λ_uncurry_cd (w : V 3) :
    ContDiffAt ℝ n (Function.uncurry Λ) (0, wick w) :=
  Λ_cd contDiffAt_fst contDiffAt_snd det_mink_add_zero

lemma res_uncurry_cd (w : V 3) :
    ContDiffAt ℝ n (Function.uncurry res) (0, wick w) :=
  res_cd contDiffAt_fst contDiffAt_snd det_mink_add_zero (wick_ne_zero w)

lemma δΛ_cd {w : E → V 3} (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => δΛ (w y)) x :=
  ((Λ_uncurry_cd (w x)).fderiv_right le_rfl).fun_comp (f := fun y => (0, wick (w y))) x
    (contDiffAt_const.prodMk (wick_cd hw))

lemma δres_cd {w : E → V 3} (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => δres (w y)) x :=
  ((res_uncurry_cd (w x)).fderiv_right le_rfl).fun_comp (f := fun y => (0, wick (w y))) x
    (contDiffAt_const.prodMk (wick_cd hw))

section
variable {a : ℝ → H} {k : ℝ → X}
  (ha : HasDerivAt a m 0) (hk : HasDerivAt k ξ 0)
  (ha0 : a 0 = 0) (hk0 : k 0 = wick w)
include ha hk ha0 hk0

lemma Λ_deriv : HasDerivAt (fun t => Λ (a t) (k t)) (δΛ w (m, ξ)) 0 :=
  let hd : HasFDerivAt (Function.uncurry Λ) (δΛ w) (0, wick w) :=
    ((Λ_uncurry_cd w).differentiableAt one_ne_zero).hasFDerivAt
  let hh := hd.comp_hasDerivAt_of_eq 0 (ha.prodMk hk) (Prod.ext ha0.symm hk0.symm)
  hh

lemma res_deriv : HasDerivAt (fun t => res (a t) (k t)) (δres w (m, ξ)) 0 :=
  let hd : HasFDerivAt (Function.uncurry res) (δres w) (0, wick w) :=
    ((res_uncurry_cd w).differentiableAt one_ne_zero).hasFDerivAt
  let hh := hd.comp_hasDerivAt_of_eq 0 (ha.prodMk hk) (Prod.ext ha0.symm hk0.symm)
  hh

omit hk hk0 ha0 in
private lemma plus_mat_deriv : HasDerivAt (fun t => mat (mink + a t)) (mat m) 0 :=
  mat.hasFDerivAt.comp_hasDerivAt _ (ha.const_add _)

lemma quad_deriv :
    HasDerivAt (fun t => quadChar (mink + a t) (k t))
      (-2 * (ray w ⬝ᵥ ξ) - bil (mat m) (ray w) (ray w)) 0 := by
  have hm : (mat (mink + a 0)).det ≠ 0 := by rw [ha0]; exact det_mink_add_zero
  have h := hk.dotProduct (((plus_mat_deriv ha).matrix_inv hm).matrix_mulVec hk)
  rw [ha0, hk0, add_zero, mink_wick, dotProduct_add, neg_mulVec, dotProduct_neg,
    dotProduct_neg, ← mulVec_mulVec, mink_wick, ← mulVec_mulVec, dot_mv,
    dot_mv (wick w), (isSymm_mat mink).inv.eq, mink_wick, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_comm ξ] at h
  rw [show ∀ a b : ℝ, -a + (-b + -a) = -2 * a - b by intros; ring] at h
  exact h

private lemma δΛ_res_aux (hw : w ⬝ᵥ w = 1) :
    (2 : ℝ) • (δΛ w (m, ξ) * tt w) + Λ 0 (wick w) * δres w (m, ξ) =
      (-2 * (ray w ⬝ᵥ ξ) - bil (mat m) (ray w) (ray w)) • (1 : D) := by
  have h := (Λ_deriv ha hk ha0 hk0).matrix_mul (res_deriv ha hk ha0 hk0)
  rw [ha0, hk0, res_wick hw, Matrix.mul_smul] at h
  apply h.unique
  refine ((quad_deriv ha hk ha0 hk0).smul_const (1 : D)).congr_of_eventuallyEq ?_
  have hm : (mat (mink + a 0)).det ≠ 0 := by rw [ha0]; exact det_mink_add_zero
  have hne : k 0 ≠ 0 := by rw [hk0]; exact wick_ne_zero w
  filter_upwards [(plus_mat_deriv ha).continuousAt.matrix_det.eventually_ne hm,
    hk.continuousAt.eventually_ne hne] with t ht ht' using Λ_res ht ht'

end

private lemma segderiv (z : E) : HasDerivAt (fun t : ℝ => t • z) z 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).smul_const z
  rwa [one_smul] at h

lemma δΛ_res (hw : w ⬝ᵥ w = 1) (m : H) (ξ : X) :
    (2 : ℝ) • (δΛ w (m, ξ) * tt w) + Λ 0 (wick w) * δres w (m, ξ) =
      (-2 * (ray w ⬝ᵥ ξ) - bil (mat m) (ray w) (ray w)) • (1 : D) :=
  δΛ_res_aux (segderiv m) ((segderiv ξ).const_add (wick w))
    (zero_smul ..) (by rw [zero_smul, add_zero]) hw

lemma crossing (hw : w ⬝ᵥ w = 1) (ξ : X) :
    tt w * δΛ w (0, ξ) * tt w = -(ray w ⬝ᵥ ξ) • tt w := by
  have h := congrArg (tt w * ·) (δΛ_res hw 0 ξ)
  rw [Matrix.mul_add, ← mul_assoc (tt w), tt_Λ hw, Matrix.zero_mul, add_zero,
    Matrix.mul_smul, Matrix.mul_smul, mul_one, map_zero, bil, zero_mulVec,
    dotProduct_zero, sub_zero, neg_mul, ← mul_neg, mul_smul, ← mul_assoc] at h
  exact smul_right_injective _ two_ne_zero h

/-- Linear response to a metric and covector perturbation, in frame slots.
The TT part of this choice is immaterial; we take half the derivative
of the residue formula. -/
def polarize (w : V 3) : H × X →L[ℝ] D :=
  (2 : ℝ)⁻¹ • δres w

lemma polarize_apply (w : V 3) (q : H × X) :
    polarize w q = (2 : ℝ)⁻¹ • δres w q := rfl

lemma polarize_cd {w : E → V 3} (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => polarize (w y)) x :=
  (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (δres_cd hw)

lemma polarize_Λ (hw : w ⬝ᵥ w = 1)
    (heik : bil (mat m) (ray w) (ray w) = -2 * (ray w ⬝ᵥ ξ)) (ht : TT w h) :
    (δΛ w (m, ξ) + Λ 0 (wick w) * polarize w (m, ξ)) *ᵥ h = 0 := by
  have a := congrArg (fun d => d *ᵥ h) (δΛ_res hw m ξ)
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, ht.tt_eq, heik, sub_self,
    zero_smul, zero_mulVec] at a
  rw [polarize_apply, Matrix.mul_smul, add_mulVec, smul_mulVec,
    ← smul_eq_zero_iff_right (show (2 : ℝ) ≠ 0 from two_ne_zero),
    smul_add, smul_inv_smul₀ two_ne_zero]
  exact a

lemma polarize_c (hw : w ⬝ᵥ w = 1)
    (heik : bil (mat m) (ray w) (ray w) = -2 * (ray w ⬝ᵥ ξ)) (ht : TT w h) :
    (cFlat ξ + cFlat (wick w) * polarize w (m, ξ)) *ᵥ h = 0 := by
  let a : ℝ → H := fun t => t • m
  let k : ℝ → X := fun t => wick w + t • ξ
  have ha : HasDerivAt a m 0 := segderiv m
  have hk : HasDerivAt k ξ 0 := (segderiv ξ).const_add _
  have a0 : a 0 = 0 := zero_smul ..
  have k0 : k 0 = wick w := by simp only [k, zero_smul, add_zero]
  have kne : k 0 ≠ 0 := k0.symm ▸ wick_ne_zero w
  have kc : ContDiffAt ℝ 1 k 0 :=
    (contDiffAt_const (c := wick w)).add (contDiffAt_id.smul contDiffAt_const)
  have f : ContDiffAt ℝ 1 (fun t => (EAlg.TT.gaugeFix (k t) (cFlat (k t)))ᵀ * W) 0 :=
    (EAlg.TT.gaugeFix_cd kc (cFlat_cd kc) (cFlat_det kne)).matrix_transpose.matrix_mul
      contDiffAt_const
  have rhs := (quad_deriv ha hk a0 k0).smul (f.differentiableAt one_ne_zero).hasDerivAt
  have c : HasDerivAt (fun t => cFlat (k t)) (cFlat ξ) 0 := by
    simp only [k, cFlat_add, cFlat_smul]
    exact (segderiv _).const_add _
  have lhs := c.matrix_mul (res_deriv ha hk a0 k0)
  have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [kc.continuousAt.eventually_ne kne] with t hne using c_res hne (a t)))
  replace eq := congrArg (fun c => c *ᵥ h) eq
  rw [a0, k0, add_mulVec, ← mulVec_mulVec, ht.res_tt hw, mulVec_smul,
    add_zero, quad_wick hw, heik, sub_self, zero_smul, zero_smul, add_zero,
    zero_mulVec] at eq
  rw [polarize_apply, Matrix.mul_smul, add_mulVec, smul_mulVec,
    ← smul_eq_zero_iff_right (show (2 : ℝ) ≠ 0 from two_ne_zero),
    smul_add, smul_inv_smul₀ two_ne_zero]
  exact eq

end Symbols

/-! ### Physical choice of gauge and operators -/

open Render Render.Gravity WJ Cyl

def block (g : Jet1 H) (Y : X) : Block := (A g.1 Y, B g.1 Y, chr g)

def panel (g : Fabric) (Y : VField) : BlockField :=
  Cyl.puncture fun x => block (rj1 g x) (Y x)

def F (g : Fabric) (Y : VField) (h : Fabric) : Fabric :=
  grav (g + h) - grav g + gaugeZ (panel g Y) (gaugeC (panel g Y) h)

def P (g : Fabric) (Y : VField) (h : Fabric) : Fabric :=
  gravLin g h + gaugeZ (panel g Y) (gaugeC (panel g Y) h)

def quadJet (g h : Jet2 H) : H :=
  (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (ein 0)) g h h

def quad (g h : Fabric) : Fabric :=
  Cyl.puncture fun x => quadJet (rj2 g x) (rj2 h x)

lemma block_A (g : Jet1 H) (Y : X) :
    (block g Y).A = A g.1 Y :=
  symmMat_of_isSymm (A_symm ..)

lemma block_B (g : Jet1 H) (Y : X) :
    (block g Y).B = B g.1 Y :=
  symmMat_of_isSymm (B_symm ..)

lemma block_gamma (g : Jet1 H) (Y : X) : (block g Y).gamma = chr g := rfl

lemma block_pos {g : Jet1 H} {Y : X} (hg : Lorentz (mat g.1)) (hy : bil (mat g.1) Y Y < 0) :
    (block g Y).Pos := by
  rw [Block.Pos, block_A, block_B]
  exact ⟨A_pos hg hy, B_pos hg hy⟩

lemma block_smul_pole (g : Jet1 H) {a : ℝ} (ha : a ≠ 0) (Y : X) :
    block g (a • Y) = block g Y := by rw [block, A_smul ha, B_smul ha]; rfl

lemma block_scale (g : Jet1 H) (Y : X) (a : ℝ) :
    block (scaleJet1 a g) Y = scaleBlock a (block g Y) := by
  rw [block, chr_scale]; rfl

lemma panel_eq (g : Fabric) (Y : VField) {z} (hz : z ≠ 0) :
    panel g Y z = block (rj1 g z) (Y z) := by
  rw [panel, puncture, Set.indicator_of_mem (show z ∈ ({0} : Set X)ᶜ from hz)]

lemma panel_A (g : Fabric) (Y : VField) {z} (hz : z ≠ 0) :
    (panel g Y z).A = A (g z) (Y z) := by
  rw [panel_eq g Y hz, block_A]
  rfl

lemma panel_B (g : Fabric) (Y : VField) {z} (hz : z ≠ 0) :
    (panel g Y z).B = B (g z) (Y z) := by
  rw [panel_eq g Y hz, block_B]
  rfl

lemma panel_pos {g : Fabric} {Y : VField} (hg : ∀ z, z ≠ 0 → Lorentz (mat (g z)))
    (hy : ∀ z, z ≠ 0 → bil (mat (g z)) (Y z) (Y z) < 0) :
    (panel g Y).Pos := by
  intro z hz
  rw [panel_eq g Y hz]
  exact block_pos (hg z hz) (hy z hz)

lemma panel_adapted (g : Fabric) (Y : VField) :
    (panel g Y).Adapted g := by
  intro z hz
  rw [panel_eq g Y hz, block_gamma]

lemma block_cd {g : E → Jet1 H} {Y : E → X}
    (hg : ContDiffAt ℝ n g x) (hy : ContDiffAt ℝ n Y x)
    (hl : Lorentz (mat (g x).1)) (ht : bil (mat (g x).1) (Y x) (Y x) < 0) :
    ContDiffAt ℝ n (fun y => block (g y) (Y y)) x := by
  unfold block
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (chr_cd hg hl.det_ne))
  · exact smooth_A hg.fst hy hl ht
  · exact smooth_B hg.fst hy hl ht

lemma block_symbol (g : Jet1 H) (Y ξ : X) :
    gaugeSymbol (block g Y) ξ = cSym g.1 Y ξ := by
  simp only [gaugeSymbol, cTop, block_B, ← Matrix.smul_mul, ← Matrix.sum_mul, sum_q, cSym]

lemma panel_symbol (g : Fabric) (Y : VField) {z} (hz : z ≠ 0) (ξ : X) :
    gaugeSymbol (panel g Y z) ξ = cSym (g z) (Y z) ξ := by
  rw [panel_eq g Y hz, block_symbol]
  rfl

lemma quadJet_cd {g h : E → Jet2 H}
    (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x)
    (hn : (mat (g x).1.1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => quadJet (g y) (h y)) x := by
  have a : ContDiffAt ℝ (n+1+1) (ein 0) (g x) := ein_cd contDiffAt_const contDiffAt_id hn
  have b := (((a.fderiv_right le_rfl).fderiv_right le_rfl).fun_comp _ hg).clm_apply hh
  exact (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (b.clm_apply hh)

lemma quadJet_smul (g h : Jet2 H) (a : ℝ) :
    quadJet g (a • h) = a ^ 2 • quadJet g h := by
  rw [quadJet, map_smul, map_smul, _root_.smul_apply, smul_smul a, ← sq, smul_comm]
  rfl

lemma quad_eq (g h : Fabric) {z} (hz : z ≠ 0) :
    quad g h z = quadJet (rj2 g z) (rj2 h z) := by
  rw [quad, puncture, Set.indicator_of_mem (show z ∈ ({0} : Set X)ᶜ from hz)]

lemma block_linA (g : Jet1 H) (Y : X) (m : H) (ξ : X) :
    ∑ i, ∑ j, (ξ i * ξ j) • linA (g.1 + m) (block g Y) i j = symbol g.1 Y m ξ := by
  rw [symbol, EAlg.TT.symbol, ← block_symbol g, ← block_A g, einSymbol_eq]
  simp only [linA, Pi.add_apply, smul_add, Finset.sum_add_distrib, fixA,
    gaugeSymbol, transpose_sum, transpose_smul,
    Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul]
  simp only [Matrix.mul_smul, mul_smul]

attribute [irreducible] panel F P quad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
