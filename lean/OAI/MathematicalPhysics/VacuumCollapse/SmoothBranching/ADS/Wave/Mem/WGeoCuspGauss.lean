module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle

/-! # Quadrature density of a squeezed Gaussian
Helper for equatorial cusp profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

theorem qDil_kVac_apply (s : K) (y : Y) :
    qDil s kVac y =
      KC.ofK (s⁻¹ * (K.sqrt K.pi)⁻¹ * K.exp (-(pairZ y y / s^2) / 2)) := by
  have dim : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card (Σ _ : Fin 2, Unit) = 2
    simp [Nat.card_eq_fintype_card]
  rw [qDil, kVac, dim, inv_pow, K.sq_sqrt (K.sqrt_nonneg _), mul_assoc,
    KC.ofK_mul (s⁻¹), Algebra.smul_def, pairZ_smul_left, pairZ_smul_right,
    show s⁻¹ * (s⁻¹ * pairZ y y) = pairZ y y / s^2 by ring]
  rfl

theorem squeezed_eq_qDil :
    squeezed = qDil (K.sqrt (K.real squeeze))⁻¹ kVac := by
  funext y
  rw [squeezed, qDil_kVac_apply, inv_inv]
  generalize K.real squeeze = a
  have h : K.sqrt a * (K.sqrt K.pi)⁻¹ = K.sqrt (a / K.pi) := by
    rw [← div_eq_mul_inv, div_eq_iff (K.sqrt_pos.mpr K.pi_pos).ne', mul_comm,
      ← K.sqrt_mul K.pi_pos.le, mul_div_cancel₀ _ K.pi_pos.ne']
  rw [← h]
  rcases (K.sqrt_nonneg a).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul, zero_mul, zero_smul, KC.ofK_zero]
  rw [inv_pow, div_inv_eq_mul, K.sq_sqrt (K.sqrt_pos.mp h).le,
    mul_comm (pairZ y y) a, neg_mul, Algebra.smul_def, mul_one]
  rfl

variable [RotateTheory]

theorem qRot_kVac (θ : K) : qRot θ kVac = kVac :=
  kRotate_kVac (kUnitary_phaseRot (-θ))

variable [QuadTheory]

theorem qDens_kVac {a b : K} (h : (a,b) ≠ 0) (y : Y) :
    qDens a b kVac kVac y =
      KC.ofK ((K.pi * (a^2+b^2))⁻¹ * K.exp (-pairZ y y / (a^2+b^2))) := by
  let z := KC.mk a b
  have hz : z ≠ 0 := by
    intro e
    apply h
    exact Prod.ext (by simpa [z] using congrArg KC.re e) (by simpa [z] using congrArg KC.im e)
  obtain ⟨θ, -, he⟩ := z.exists_phase_Ico
  have ha : z.abs * K.cos θ = a := by
    simpa [z] using congrArg KC.re he
  have hb : z.abs * K.sin θ = b := by
    simpa [z] using congrArg KC.im he
  have hm := qDens_eq softZ_kVac softZ_kVac (KC.abs_pos.mpr hz).ne' θ y
  rw [ha, hb, qRot_kVac, qDil_kVac_apply, KC.conj_ofK, ← KC.ofK_mul] at hm
  have hn : z.abs^2 = a^2 + b^2 := by rw [KC.sq_abs, KC.normSq_apply]; simp [z]
  rw [hm, ← hn]
  have ok : ExpOK (-(pairZ y y / z.abs^2) / 2) :=
    .of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (pairZ_self_nonneg y) (sq_nonneg _))) zero_le_two)
  rw [← sq, mul_pow, sq (K.exp _), ← K.exp_add ok ok, add_halves, neg_div,
    mul_pow, inv_pow, inv_pow, K.sq_sqrt K.pi_pos.le, mul_inv_rev]

theorem qDens_qDil_kVac {a b s : K} (h : (a,b) ≠ 0) (hs : s ≠ 0) (y : Y) :
    qDens a b (qDil s kVac) (qDil s kVac) y =
      KC.ofK ((K.pi * ((a*s)^2+(b/s)^2))⁻¹ * K.exp (-pairZ y y / ((a*s)^2+(b/s)^2))) := by
  rw [qDens_qDil softZ_kVac softZ_kVac h hs, qDens_kVac]
  simpa [Prod.ext_iff, hs] using h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
