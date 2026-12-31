module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI

/-!
# The reduced symbols in a frame

Principal symbols intertwine the pullbacks for their respective source
and target types. Thus in frame slots, with orthonormal frame carrying the
time pole, everything reduces to the flat-frame algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Matrix
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

variable {S : M}

lemma action_eq (S : M) : action S = pullMat S := by
  refine ext_mulVec fun h => ?_
  rw [action_mulVec,pullMat_mulVec]; rfl

lemma symGauge_action (S : M) (ξ : X) :
    symGauge (Sᵀ *ᵥ ξ) * Sᵀ = action S * symGauge ξ := by
  apply transpose_injective
  refine ext_mulVec fun h => ?_
  rw [transpose_mul, transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec,
    transpose_symGauge_mulVec, transpose_symGauge_mulVec, action_eq, dualMat_transpose_pullMat,
    mulVec_smul,mulVec_mulVec,mulVec_mulVec]

lemma quadChar_action (hs : S.det ≠ 0) (g : H) (ξ : X) :
    quadChar (action S *ᵥ g) (Sᵀ *ᵥ ξ) = quadChar g ξ := by
  rw [quadChar, action_eq, mulVec_mulVec, inv_mat_pullMat_transpose hs, mv_dot,
    transpose_transpose, mulVec_mulVec, ← mul_assoc, mul_inv_mat hs, one_mul]
  rfl

lemma lorenz_action (hs : S.det ≠ 0) (g : H) (ξ : X) :
    lorenz (action S *ᵥ g) (Sᵀ *ᵥ ξ) * action S = Sᵀ * lorenz g ξ := by
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, lorenz_mulVec, lorenz_mulVec,
    action_eq, rev_pullMat hs, mat_pullMat, mulVec_mulVec ξ, inv_mat_pullMat_transpose hs]
  rw [mulVec_mulVec, mul_assoc _ S, ← mul_assoc S, mul_inv_mat hs, one_mul,
    mulVec_mulVec, mulVec_mulVec]

lemma dewitt_action (hs : S.det ≠ 0) (g : H) :
    dewitt (action S *ᵥ g) * action S = weigh S * dewitt g := by
  refine ext_mulVec fun h => ?_
  rw [action_eq, ← mulVec_mulVec, ← mulVec_mulVec, dewitt_pullMat hs]

lemma einSymbol_action (hs : S.det ≠ 0) (g : H) (ξ : X) :
    einSymbol (action S *ᵥ g) (Sᵀ *ᵥ ξ) * action S = weigh S * einSymbol g ξ := by
  rw [einSymbol, einSymbol, quadChar_action hs, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, dewitt_action hs, Matrix.mul_assoc, lorenz_action hs,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ Sᵀ, symGauge_action, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, dewitt_action hs]
  simp only [Matrix.mul_assoc]

lemma B_matrix (hs : S.det ≠ 0) (g : H) (Y : X) :
    B (action S *ᵥ g) Y * action S = weigh S * B g (S *ᵥ Y) := by
  rw [B_action, Matrix.smul_mul, pull, mul_assoc, ← action_mul, mul_inv_mat hs, action_one,
    mul_one, weigh, Matrix.smul_mul, action_eq]

lemma transpose_cSym (g : H) (Y ξ : X) :
    (cSym g Y ξ)ᵀ = (2 : ℝ)⁻¹ • (B g Y * symGauge ξ) := by
  rw [cSym,transpose_smul,transpose_mul,(B_symm ..).eq,transpose_transpose]

lemma zSym_action (hs : S.det ≠ 0) (g : H) (Y ξ : X) :
    (cSym (action S *ᵥ g) Y (Sᵀ *ᵥ ξ))ᵀ * Sᵀ = weigh S * (cSym g (S *ᵥ Y) ξ)ᵀ := by
  rw [transpose_cSym, transpose_cSym, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    symGauge_action, ← Matrix.mul_assoc, B_matrix hs, Matrix.mul_assoc]

lemma cSym_action (hs : S.det ≠ 0) (g : H) (Y ξ : X) :
    cSym (action S *ᵥ g) Y (Sᵀ *ᵥ ξ) * action S =
      |S.det| • (S⁻¹ * cSym g (S *ᵥ Y) ξ) := by
  refine ext_mulVec fun h => ?_
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, cSym_mulVec, cSym_mulVec,
    mulVec_mulVec h, B_matrix hs, ← mulVec_mulVec, dualMat_weigh, smul_mulVec,
    mulVec_mulVec, mul_assoc, ← transpose_mul, mul_inv_mat hs, transpose_one, mul_one,
    mulVec_mulVec]

lemma A_matrix (hs : S.det ≠ 0) (g : H) (Y : X) :
    |S.det| • (A (action S *ᵥ g) Y * S⁻¹) =
      Sᵀ * A g (S *ᵥ Y) := by
  rw [A_action, Matrix.smul_mul, smul_inv_smul₀ (abs_ne_zero.mpr hs),
    pull, mul_assoc, mul_inv_mat hs, mul_one]

lemma gaugeSym_action (hs : S.det ≠ 0) (g : H) (Y ξ : X) :
    A (action S *ᵥ g) Y * cSym (action S *ᵥ g) Y (Sᵀ *ᵥ ξ) * action S =
      Sᵀ * A g (S *ᵥ Y) * cSym g (S *ᵥ Y) ξ := by
  rw [Matrix.mul_assoc, cSym_action hs, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.smul_mul, A_matrix hs]

lemma symbol_action (hs : S.det ≠ 0) (g : H) (Y : X) (m : H) (ξ : X) :
    symbol (action S *ᵥ g) Y (action S *ᵥ m) (Sᵀ *ᵥ ξ) * action S =
      weigh S * symbol g (S *ᵥ Y) m ξ := by
  rw [symbol, symbol, EAlg.TT.symbol, EAlg.TT.symbol, Matrix.add_mul, Matrix.mul_add,
    ← mulVec_add, einSymbol_action hs,
    Matrix.mul_assoc _ (A _ _), Matrix.mul_assoc, gaugeSym_action hs,
    Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc, zSym_action hs]
  simp only [Matrix.mul_assoc]

section

variable {g : H} (hs : S.det ≠ 0) (hg : pull (mat g) S = eta 4)
include hg

lemma action_frame : action S *ᵥ g = mink := by
  rw [action_mulVec, hg]; rfl

include hs

lemma c_frame (ξ : X) :
    cFlat (Sᵀ *ᵥ ξ) * action S =
      Sᵀ * A g (S *ᵥ e₀) * cSym g (S *ᵥ e₀) ξ := by
  have h := gaugeSym_action hs g e₀ ξ
  rw [action_frame hg, A_mink, Matrix.one_mul] at h
  exact h

lemma symbol_frame (m : H) (ξ : X) :
    W * Λ (action S *ᵥ m) (Sᵀ *ᵥ ξ) * action S =
      weigh S * symbol g (S *ᵥ e₀) m ξ := by
  rw [W_Λ, ← symbol_action hs, action_frame hg]

end

/-! ## Coframes

Here `S` takes coordinate vectors to their components in an orthonormal
frame `S⁻¹`. Fields of metric type in the frame are converted to coordinate
slots by `action S`. Convert output stresses, of dual-density type,
back into the frame in the TT normalization by `decode S`.
-/

def encode (S : M) : D := weigh S * W

def decode (S : M) : D := W⁻¹ * weigh S⁻¹

lemma decode_encode (hs : S.det ≠ 0) : decode S * encode S = 1 := by
  rw [decode, encode, mul_assoc, ← mul_assoc (weigh _), ← weigh_mul, mul_inv_mat hs,
    weigh_one, one_mul, inv_mul_mat det_W]

lemma encode_decode (hs : S.det ≠ 0) : encode S * decode S = 1 := by
  rw [encode, decode, mul_assoc, ← mul_assoc W, mul_inv_mat det_W, one_mul,
    ← weigh_mul, inv_mul_mat hs, weigh_one]

lemma encode_one : encode 1 = W := by rw [encode, weigh_one, one_mul]

lemma decode_one : decode 1 = W⁻¹ := by rw [decode, inv_one, weigh_one, mul_one]

lemma W_decode (hs : S.det ≠ 0) : W * decode S = |S.det|⁻¹ • (action S)ᵀ := by
  rw [decode, ← mul_assoc, mul_inv_mat det_W, one_mul, weigh, det_nonsing_inv,
    Ring.inverse_eq_inv, abs_inv,
    action_eq, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)]

lemma encode_mul (S T : M) : encode (S * T) = weigh T * encode S := by
  rw [encode, weigh_mul, mul_assoc]; rfl

lemma decode_mul (S T : M) : decode (S * T) = decode S * weigh T⁻¹ := by
  rw [decode, Matrix.mul_inv_rev, weigh_mul, ← mul_assoc]; rfl

lemma decode_mul_weigh (S : M) {T : M} (ht : T.det ≠ 0) :
    decode (S * T) * weigh T = decode S := by
  rw [decode_mul, mul_assoc, ← weigh_mul, mul_inv_mat ht, weigh_one, mul_one]

lemma weigh_scalar {a : ℝ} (ha : a ≠ 0) :
    weigh (a • (1 : M)) = a^2 • 1 := by
  have h : |(a • (1 : M)).det| = a^2 * a^2 := by
    rw [det_smul, Fintype.card_fin, det_one, mul_one, show 4 = 2+2 from rfl, pow_add,
      abs_of_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg a))]
  rw [weigh,h,inv_scalar ha,← action_eq, action_smul,action_one, transpose_smul,
    transpose_one, mul_smul, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ha)]

lemma weigh_smul {a : ℝ} (ha : a ≠ 0) (S : M) :
    weigh (a • S) = a^2 • weigh S := by
  rw [show a • S = S * (a • (1 : M)) by rw [Matrix.mul_smul,mul_one],
    weigh_mul,weigh_scalar ha,Matrix.smul_mul,one_mul]

lemma encode_smul {a : ℝ} (ha : a ≠ 0) (S : M) :
    encode (a • S) = a^2 • encode S := by
  rw [encode,weigh_smul ha,Matrix.smul_mul]; rfl

lemma decode_smul {a : ℝ} (ha : a ≠ 0) (S : M) :
    decode (a • S) = (a^2)⁻¹ • decode S := by
  rw [decode,mat_inv_real_smul,weigh_smul (inv_ne_zero ha),Matrix.mul_smul,inv_pow]; rfl

lemma encode_orth (hs : Sᵀ * S = 1) : encode S = W * action S := by
  have hd : |S.det| = 1 := by
    have h := congrArg det hs
    rw [det_mul,det_transpose,det_one,← sq] at h
    rw [← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]
  rw [encode,weigh,hd,one_smul,← action_eq, transpose_action_W, inv_eq_left_inv hs,
    transpose_transpose]

lemma encode_rotate (hs : Sᵀ * S = 1) (T : M) :
    encode (S * T) = encode T * action S := by
  rw [encode_mul,encode_orth hs,← mul_assoc]; rfl

lemma decode_rotate (hs : Sᵀ * S = 1) (T : M) :
    decode (S * T) = action Sᵀ * decode T := by
  rw [decode_mul,decode,decode]
  suffices hc : W⁻¹ * weigh S⁻¹ = action Sᵀ * W⁻¹ by rw [hc,mul_assoc]
  rw [inv_eq_left_inv hs]
  apply W_pos.isUnit.mul_right_cancel
  rw [mul_assoc, ← encode, encode_orth (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hs),
    ← mul_assoc, inv_mul_mat det_W, one_mul, mul_assoc, inv_mul_mat det_W, mul_one]

lemma bg_mul (S T : M) : bg (S * T) = action T *ᵥ bg S := by
  rw [bg,action_mul,← mulVec_mulVec]; rfl

lemma vert_mul (S T : M) : vert (S * T) = T⁻¹ *ᵥ vert S := by
  rw [vert,Matrix.mul_inv_rev,← mulVec_mulVec]; rfl

lemma bg_smul (a : ℝ) (S : M) : bg (a • S) = a^2 • bg S := by
  rw [bg,action_smul,smul_mulVec]; rfl

lemma vert_smul (a : ℝ) (S : M) : vert (a • S) = a⁻¹ • vert S := by
  rw [vert,mat_inv_real_smul,smul_mulVec]; rfl

lemma orth_coframe {T : M} (hs : S.det ≠ 0) (ht : T.det ≠ 0)
    (hg : bg S = bg T) (hy : vert S = vert T) :
    (S * T⁻¹)ᵀ * (S * T⁻¹) = 1 := by
  have h := plus_bg hs
  rw [hg,hy,plus_bg ht,pull,mul_one,pull,mul_one] at h
  rw [transpose_mul,mul_assoc,← mul_assoc Sᵀ, ← h,mul_assoc,mul_inv_mat ht,mul_one,
    ← transpose_mul,mul_inv_mat ht, transpose_one]

section
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {n : ℕ∞ω} {S : E → M}

lemma det_inv_ne {S : M} (hs : S.det ≠ 0) : S⁻¹.det ≠ 0 := by
  rw [det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero hs

lemma encode_cd (hc : ContDiffAt ℝ n S x) (hs : (S x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => encode (S y)) x :=
  (weigh_cd hc hs).matrix_mul contDiffAt_const

lemma decode_cd (hc : ContDiffAt ℝ n S x) (hs : (S x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => decode (S y)) x :=
  contDiffAt_const.matrix_mul (weigh_cd (hc.matrix_inv hs) (det_inv_ne hs))

end

lemma covector_back (hs : S.det ≠ 0) (ξ : X) :
    Sᵀ *ᵥ S⁻¹ᵀ *ᵥ ξ = ξ := by
  rw [mulVec_mulVec, ← transpose_mul, inv_mul_mat hs, transpose_one, one_mulVec]

lemma symbol_encode (hs : S.det ≠ 0) (ξ : X) (m : H) :
    symbol (bg S) (vert S) (action S *ᵥ m) ξ * action S =
      encode S * Λ m (S⁻¹ᵀ *ᵥ ξ) := by
  rw [encode,mul_assoc,W_Λ,← mul_vert hs,← symbol_action hs,covector_back hs]; rfl

lemma symbol_decode (hs : S.det ≠ 0) (ξ : X) (m : H) :
    decode S * symbol (bg S) (vert S) (action S *ᵥ m) ξ * action S =
      Λ m (S⁻¹ᵀ *ᵥ ξ) := by
  rw [mul_assoc,symbol_encode hs,← mul_assoc,decode_encode hs,one_mul]

lemma gauge_encode (hs : S.det ≠ 0) (ξ : X) :
    A (bg S) (vert S) * cSym (bg S) (vert S) ξ * action S =
      Sᵀ * cFlat (S⁻¹ᵀ *ᵥ ξ) := by
  have h := gaugeSym_action hs mink (vert S) (S⁻¹ᵀ *ᵥ ξ)
  rw [covector_back hs,mul_vert hs,A_mink,mul_one] at h
  exact h

/-! ### Symmetric principal coefficients -/

def lead (S : M) (ξ : X) : D :=
  Λ 0 (S⁻¹ᵀ *ᵥ ξ)

private def e (i : Ix) : X := Pi.single i 1

def principal (S : M) (i j : Ix) : D :=
  (2 : ℝ)⁻¹ • (lead S (Pi.single i 1 + Pi.single j 1) -
    lead S (Pi.single i 1) - lead S (Pi.single j 1))

lemma principal_symm (S : M) (i j : Ix) :
    principal S j i = principal S i j := by
  rw [principal, principal, add_comm, sub_right_comm]

lemma lead_smul (a : ℝ) (S : M) (ξ : X) :
    lead (a • S) ξ = (a^2)⁻¹ • lead S ξ := by
  rw [lead,mat_inv_real_smul,transpose_smul,smul_mulVec,Λ_smul,inv_pow]; rfl

lemma principal_smul (a : ℝ) (S : M) (i j : Ix) :
    principal (a • S) i j = (a^2)⁻¹ • principal S i j := by
  simp only [principal,lead_smul,← smul_sub]; rw [smul_comm]

lemma lead_adjoint (S : M) (ξ : X) :
    (lead S ξ)ᵀ * W = W * lead S ξ :=
  transpose_Λ_W det_mink_add_zero _

lemma principal_adjoint (S : M) (i j : Ix) :
    (principal S i j)ᵀ * W = W * principal S i j := by
  simp only [principal,transpose_smul,transpose_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, lead_adjoint]

lemma principal_eq {a : Ix → Ix → D}
    (ha : ∀ ξ : X, (∑ i, ∑ j, (ξ i * ξ j) • a i j) = lead S ξ) (i j : Ix) :
    principal S i j = (2 : ℝ)⁻¹ • (a i j + a j i) := by
  simp only [principal, ← ha, Pi.add_apply, add_mul, mul_add, add_smul,
    Finset.sum_add_distrib]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
    one_smul]
  simp
  module

private lemma principal_sum_aux {a : Ix → Ix → D}
    (ha : ∀ ξ : X, (∑ i, ∑ j, (ξ i * ξ j) • a i j) = lead S ξ) (ξ : X) :
    (∑ i, ∑ j, (ξ i * ξ j) • principal S i j) = lead S ξ := by
  simp only [principal_eq ha, smul_comm _ (2 : ℝ)⁻¹, ← Finset.smul_sum]
  simp only [smul_add,Finset.sum_add_distrib]
  have h : (∑ i, ∑ j, (ξ i * ξ j) • a j i) = lead S ξ := by
    rw [Finset.sum_comm, ← ha]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [ha,h,← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

open Render WJ Render.Gravity in
lemma principal_witness (hs : S.det ≠ 0) (grad : Ix → H) (ξ : X) :
    (∑ i, ∑ j, (ξ i * ξ j) •
      (decode S * linA (bg S) (block (bg S,grad) (vert S)) i j * action S)) = lead S ξ := by
  have h := block_linA (bg S,grad) (vert S) 0 ξ
  simp only [add_zero] at h
  rw [lead,← symbol_decode hs, mulVec_zero, ← h]
  simp only [Matrix.mul_sum]
  simp only [Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma principal_sum (hs : S.det ≠ 0) (ξ : X) :
    (∑ i, ∑ j, (ξ i * ξ j) • principal S i j) = lead S ξ :=
  principal_sum_aux (principal_witness hs 0) ξ

/-- Coefficient of spatial derivative `i` in the commutator with a scalar
phase whose gradient is `ξ`. -/
def flux (S : M) (ξ : X) (i : Ix) : D :=
  (-2 : ℝ) • ∑ j, ξ j • principal S i j

lemma flux_sum (hs : S.det ≠ 0) (ξ : X) :
    (∑ i, ξ i • flux S ξ i) = (-2 : ℝ) • lead S ξ := by
  rw [← principal_sum hs]
  simp only [flux, smul_comm _ (-2 : ℝ), ← Finset.smul_sum]
  simp only [Finset.smul_sum,smul_smul]

lemma flux_adjoint (S : M) (ξ : X) (i : Ix) :
    (flux S ξ i)ᵀ * W = W * flux S ξ i := by
  simp only [flux,transpose_smul,transpose_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sum_mul, Matrix.mul_sum, principal_adjoint]

private lemma lead_path (hs : S.det ≠ 0) (ξ : X) (i : Ix) :
    HasDerivAt (fun t : ℝ => lead S (ξ + t • e i)) (-flux S ξ i) 0 := by
  have hd (j : Ix) : HasDerivAt (fun t : ℝ => (ξ + t • e i) j) (e i j) 0 := by
    simpa only [Pi.add_apply,Pi.smul_apply,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (e i j)).const_add (ξ j))
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hd j).mul (hd k)).smul_const (principal S j k)
  simp only [zero_smul,add_zero,Pi.mul_apply,principal_sum hs] at d
  suffices h : -flux S ξ i =
      ∑ j, ∑ k, (e i j * ξ k + ξ j * e i k) • principal S j k by rw [h]; exact d
  simp only [add_smul,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [e, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul,mul_one,mul_zero,
    ite_smul,zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, flux, neg_smul,
    neg_neg,two_smul ℝ]
  simp only [principal_symm S i]

variable {w : V 3}

private lemma flux_unit (hs : S.det ≠ 0) (w : V 3) (i : Ix) :
    -flux S (Sᵀ *ᵥ wick w) i = δΛ w (0, S⁻¹ᵀ *ᵥ e i) := by
  refine (lead_path hs _ i).unique ?_
  have h : HasDerivAt (fun t : ℝ => wick w + t • (S⁻¹ᵀ *ᵥ e i)) (S⁻¹ᵀ *ᵥ e i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (S⁻¹ᵀ *ᵥ e i)).const_add (wick w)
  simp only [lead,mulVec_add,mulVec_mulVec,← transpose_mul,mul_inv_mat hs,
    transpose_one,one_mulVec,mulVec_smul]
  exact Λ_deriv (hasDerivAt_const _ _) h rfl (by simp)

lemma flux_cross (hs : S.det ≠ 0) (hw : w ⬝ᵥ w = 1)
    {ξ : X} {a : ℝ} (he : S⁻¹ᵀ *ᵥ ξ = a • wick w) (i : Ix) :
    tt w * flux S ξ i * tt w = (a * (S⁻¹ *ᵥ ray w) i) • tt w := by
  have hf : flux S ξ i = a • flux S (Sᵀ *ᵥ wick w) i := by
    nth_rw 1 [← covector_back hs ξ]
    rw [he,mulVec_smul]
    simp only [flux,Pi.smul_apply,smul_assoc,← Finset.smul_sum]
    rw [smul_comm]
  rw [hf, Matrix.mul_smul, Matrix.smul_mul, neg_eq_iff_eq_neg.mp (flux_unit hs w i)]
  rw [Matrix.mul_neg,Matrix.neg_mul,crossing hw,dot_mv,transpose_transpose,e,
    dotProduct_single_one, neg_smul, neg_neg, smul_smul]

lemma lead_aligned {ξ : X} {a : ℝ} (he : S⁻¹ᵀ *ᵥ ξ = a • wick w) :
    lead S ξ = a^2 • Λ 0 (wick w) := by
  rw [lead, he, Λ_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
