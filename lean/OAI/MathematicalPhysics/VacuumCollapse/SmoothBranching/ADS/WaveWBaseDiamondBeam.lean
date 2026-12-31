module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI

/-!
# Circular coordinates and the center-to-wall change

Linear algebra for the coherent states in `K`.

* `Grav.kLabelV`, `Grav.kLabelW` are circular variables v,w. Energy identity.
* Undoing wall quarter rotations at `twWall`:
  `TT.beamV_twWall`, `TT.beamW_twWall`.
* `Diamond.exponent`, the normalized coherent-response exponent for a unitary.
  Nonpositive real part. The exponential is supported where the mismatch
  of circular variables has price 0 or better.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack KSpin Matrix

variable [Zoom]

namespace Grav

def kLabelV (Z : Zond) : CVec 2 :=
  (2 : KC)⁻¹ • (asSpin Z.1 + KC.I • asSpin Z.2)

def kLabelW (Z : Zond) : CVec 2 :=
  (2 : KC)⁻¹ • (asSpin Z.1 - KC.I • asSpin Z.2)

theorem kLabel_add (Z : Zond) : kLabelV Z + kLabelW Z = asSpin Z.1 := by
  unfold kLabelV kLabelW
  rw [← smul_add, add_add_sub_cancel, ← two_smul KC, inv_smul_smul₀ two_ne_zero]

theorem kLabel_sub (Z : Zond) : kLabelV Z - kLabelW Z = KC.I • asSpin Z.2 := by
  unfold kLabelV kLabelW
  rw [← smul_sub, sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left,
    ← two_smul KC, inv_smul_smul₀ two_ne_zero]

private theorem spinEnergy (z : Sp) :
    star (asSpin z) ⬝ᵥ asSpin z = ((z ⬝ᵥ z : K) : KC) := by
  apply KC.ext <;>
    simp [dotProduct, asSpin, Fin.sum_univ_two, Fin.sum_univ_four, KC.star_def] <;> ring

theorem kLabel_energy (Z : Zond) :
    2 * (twEnergy Z : KC) =
      star (kLabelV Z) ⬝ᵥ kLabelV Z + star (kLabelW Z) ⬝ᵥ kLabelW Z := by
  let v := kLabelV Z
  let w := kLabelW Z
  calc
    _ = (star (v+w) ⬝ᵥ (v+w) + star (v-w) ⬝ᵥ (v-w)) / 2 := by
      rw [kLabel_add, kLabel_sub, star_smul, smul_dotProduct, dotProduct_smul,
        spinEnergy, spinEnergy, smul_smul, KC.star_def, KC.conj_I, neg_mul, KC.I_mul_I, neg_neg,
        one_smul]
      simp only [twEnergy, erg, KC.ofK_add, KC.ofK_div, KC.ofK_ofNat]
      ring
    _ = star v ⬝ᵥ v + star w ⬝ᵥ w := by
      simp only [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring

end Grav

namespace TT
open Grav

theorem kWallQuarter_eq :
    kWallQuarter = (↑((K.sqrt 2)⁻¹) : KC) • (1 + KC.I • pauli 2) := by
  have h (c : K) :
      c • arr4 (0 : K) 0 (-1) 1 = packQ (arr3 0 0 (-c)) c := by
    funext i; fin_cases i <;> simp [packQ]
  rw [kWallQuarter, qmat, h, reQ_packQ, imQ_packQ]
  simp only [psigma, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2, KC.ofK_zero, KC.ofK_neg,
    zero_smul, zero_add]
  rw [neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_comm KC.I]

private lemma pauli2_hermitian : (pauli 2)ᴴ = pauli 2 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [pauli, mat2, KC.star_def]

private lemma pauli2_sq : pauli 2 * pauli 2 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [pauli, mat2, Matrix.mul_apply, Fin.sum_univ_two]

theorem kWallQuarter_dagger :
    kWallQuarterᴴ = (↑((K.sqrt 2)⁻¹) : KC) • (1 - KC.I • pauli 2) := by
  simp only [kWallQuarter_eq, conjTranspose_smul, KC.star_def, KC.conj_ofK,
    conjTranspose_add, conjTranspose_one, pauli2_hermitian, KC.conj_I, neg_smul,
    sub_eq_add_neg]

theorem kWallQuarter_unitary : kWallQuarterᴴ * kWallQuarter = 1 := by
  rw [kWallQuarter_dagger, kWallQuarter_eq, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← KC.ofK_mul, ← sq, inv_pow, K.sq_sqrt zero_le_two, KC.ofK_inv, KC.ofK_ofNat]
  have h : (1 - KC.I • pauli 2) * (1 + KC.I • pauli 2) = 1 + 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      KC.I_mul_I, pauli2_sq, neg_one_smul, ← sub_eq_add_neg,
      sub_sub_eq_add_sub, add_right_comm 1, add_sub_cancel_right]
  rw [h, ← two_smul KC, inv_smul_smul₀ two_ne_zero]

private theorem spinSpK (z : Sp) : asSpin (spK z) = pauli 2 *ᵥ asSpin z := by
  rw [spK, spSigma, asSpin_asReal]
  simp [psigma, Fin.sum_univ_three, Pi.single_apply]

private theorem fromK (c : K) (z : CVec 2) : c • z = (c : KC) • z :=
  funext fun i => KC.smul_def c (z i)

theorem kLabelV_twWall (Z : Zond) :
    kLabelV (twWall Z) = kWallQuarterᴴ *ᵥ kLabelV Z := by
  simp only [kLabelV, twWall, Prod.smul_fst, Prod.smul_snd, sub_eq_add_neg,
    asSpin_smul, asSpin_add, asSpin_neg, spinSpK, fromK]
  rw [smul_comm KC.I, ← smul_add, mulVec_smul, kWallQuarter_dagger, smul_mulVec,
    sub_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
  congr 2
  rw [smul_add, smul_neg, smul_add KC.I (pauli 2 *ᵥ asSpin Z.1), smul_smul, KC.I_mul_I,
    neg_one_smul]
  abel

theorem kLabelW_twWall (Z : Zond) :
    kLabelW (twWall Z) = kWallQuarter *ᵥ kLabelW Z := by
  simp only [kLabelW, twWall, Prod.smul_fst, Prod.smul_snd, sub_eq_add_neg,
    asSpin_smul, asSpin_add, asSpin_neg, spinSpK, fromK]
  rw [smul_comm KC.I, ← smul_neg, ← smul_add, mulVec_smul, kWallQuarter_eq, smul_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_neg, mulVec_smul]
  congr 2
  rw [smul_add, smul_neg, smul_add KC.I (pauli 2 *ᵥ asSpin Z.1), smul_neg,
    smul_smul, KC.I_mul_I, neg_one_smul]
  abel

theorem beamV_twWall (Z : Zond) : beamV (twWall Z) = kLabelV Z := by
  change kWallQuarter *ᵥ kLabelV _ = _
  rw [kLabelV_twWall, mulVec_mulVec, mul_eq_one_comm.mp kWallQuarter_unitary, one_mulVec]

theorem beamW_twWall (Z : Zond) : beamW (twWall Z) = kLabelW Z := by
  change kWallQuarterᴴ *ᵥ kLabelW _ = _
  rw [kLabelW_twWall, mulVec_mulVec, kWallQuarter_unitary, one_mulVec]

end TT

namespace Diamond
open Grav

/-- Normalized coherent exponent. -/
def exponent (Z : Zond) (U : CMat 2) : KC :=
  star (kLabelW Z) ⬝ᵥ (U *ᵥ kLabelV Z) - twEnergy Z

private lemma normSq_vec (z : CVec 2) :
    (star z ⬝ᵥ z).re = ∑ i, (z i).normSq := by
  simp only [dotProduct, Pi.star_apply, KC.star_def, mul_comm _ (z _), KC.mul_conj,
    Fin.sum_univ_two, KC.add_re, KC.ofK_re]

theorem exponent_re (Z : Zond) {U : CMat 2} (hU : Uᴴ * U = 1) :
    (exponent Z U).re =
      -(∑ i, ((U *ᵥ kLabelV Z - kLabelW Z) i).normSq) / 2 := by
  rw [exponent, ← normSq_vec, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    show star (U *ᵥ kLabelV Z) ⬝ᵥ (U *ᵥ kLabelV Z) =
      star (kLabelV Z) ⬝ᵥ kLabelV Z by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec],
    Matrix.star_dotProduct (U *ᵥ kLabelV Z)]
  simp only [KC.sub_re, KC.star_def, KC.conj_re]
  have h := congrArg KC.re (kLabel_energy Z)
  rw [two_mul, KC.add_re, KC.add_re] at h
  linear_combination -h / 2

theorem exponent_nonpos (Z : Zond) {U : CMat 2} (hU : Uᴴ * U = 1) :
    (exponent Z U).re ≤ 0 := by
  rw [exponent_re _ hU]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => KC.normSq_nonneg _)) zero_le_two

theorem exponent_ok (Z : Zond) {U : CMat 2} (hU : Uᴴ * U = 1) :
    ExpOK (exponent Z U).re :=
  .of_nonpos (exponent_nonpos _ hU)

theorem price_exp_exponent (Z : Zond) {U : CMat 2} (hU : Uᴴ * U = 1) :
    Price 0 (exponent Z U).exp := by
  rw [← price_norm_iff, KC.abs_exp (exponent_ok _ hU)]
  exact Price.one.of_le (K.exp_nonneg (exponent_ok _ hU))
    ((K.exp_le_exp .zero (exponent_nonpos _ hU)).trans_eq K.exp_zero)

theorem price_mismatch {Z : Zond} {U : CMat 2} (hU : Uᴴ * U = 1)
    (h : (exponent Z U).exp ≠ 0) :
    Price 0 (U *ᵥ kLabelV Z - kLabelW Z) := by
  have p := (exponent Z U).exp.abs_nonneg.lt_of_ne
    (Ne.symm (mt KC.abs_eq_zero.mp h))
  rw [KC.abs_exp (exponent_ok _ hU)] at p
  have h₁ := Price.log (exponent Z U).re.exp
  rw [K.log_exp (exponent_ok _ hU) p, exponent_re _ hU] at h₁
  have h₂ := h₁.neg.add h₁.neg
  rw [neg_div, neg_neg, add_halves] at h₂
  intro i
  have h₃ := h₂.of_le (KC.normSq_nonneg _)
    (Finset.single_le_sum (fun j _ => KC.normSq_nonneg _) (Finset.mem_univ i))
  rw [← price_norm_iff]
  simpa only [KC.abs, zero_div] using h₃.sqrt

end Diamond

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
