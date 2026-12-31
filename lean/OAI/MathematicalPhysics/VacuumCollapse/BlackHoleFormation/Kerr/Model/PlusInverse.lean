module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusCoframe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Signature and inverse in the stationary geometry

The frame `(θ, dx, δ)` gives direct formulas for raising. We specialize
to the `xx`, `tx`, `tt` entries of the inverse matrix. In particular the
last is negative throughout the band, so we have a `Sliced` metric.

This portion of the calculation allows either sign of the mixed term
(`s` or `-s`), so as to apply also after radial coordinate shifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open scoped Matrix

/-- Hypotheses on the radial shift, for spacelike slices. -/
structure ShiftOK (p z : V 4) (σ b : ℝ) : Prop where
  small : ‖p‖ < 1/100
  hx : x z < 2
  one_le : 1 ≤ b
  eq : σ ^ 2 + b * P p (x z) = 1

variable {p z : V 4} {σ B : ℝ}

lemma shiftOK (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    ShiftOK p z (s p (x z)) (b p (x z)) :=
  ⟨hp, band_lt hz, (one_lt_b hp hz).le, profile hp _⟩

lemma ShiftOK.neg (h : ShiftOK p z σ B) : ShiftOK p z (-σ) B :=
  ⟨h.small, h.hx, h.one_le, by rw [neg_sq]; exact h.eq⟩

/-- Test vector exhibiting the negative direction. -/
def frameTime (p z : V 4) (σ B : ℝ) : V 4 :=
  frameVec p z (B * q p z) (-σ) 0

namespace ShiftOK
open scoped SmoothBranching.RealArith

variable (h : ShiftOK p z σ B)
include h

lemma bil_frameTime (u : V 4) : bil (gShift p z σ B) u (frameTime p z σ B) = -θ p z u := by
  rw [frameTime, bil_gShift, gForm, θ_frameVec h.hx (dotProduct_zero _),
    dx_frameVec h.hx (dotProduct_zero _), δ_frameVec h.hx (dotProduct_zero _),
    dotProduct_zero]
  have c := div_mul_cancel₀ (P p (x z)) (q_pos p z).ne'
  rarith [c * (B * θ p z u), h.eq * (θ p z u)]

lemma Bpos : 0 < B := one_pos.trans_le h.one_le

lemma frameTime_pos : 0 < frameTime p z σ B 0 := by
  rw [frameTime, frameVec_time, dotProduct_zero, add_zero]
  exact mul_pos (div_pos (A_pos ..) (q_pos ..)) (mul_pos h.Bpos (q_pos ..))

lemma frameTime_neg :
    bil (gShift p z σ B) (frameTime p z σ B) (frameTime p z σ B) < 0 := by
  rw [h.bil_frameTime, frameTime, θ_frameVec h.hx (dotProduct_zero _)]
  exact neg_lt_zero.mpr (mul_pos h.Bpos (q_pos ..))

lemma lorentz : Lorentz (gShift p z σ B) := by
  refine Lorentz.of_perp_pos (symm_gShift ..) h.frameTime_neg fun w he hw => ?_
  rw [bil_comm (symm_gShift ..), h.bil_frameTime, neg_eq_zero] at he
  rw [bil_gShift, gForm, he, mul_zero, zero_mul, add_zero, mul_zero, add_zero,
    zero_add, mul_assoc (B * q p z), ← sq, ← rad_sq]
  by_cases hx : fderiv ℝ x z w = 0
  · have hd : δ p z w ≠ 0 := by
      intro hzero
      apply hw
      rw [← frameVec_repr h.hx p w, he, hx, hzero, frameVec_zero]
    rw [hx, zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_pos (q_pos ..) (sq_pos_of_pos (rad_pos_iff.mpr hd))
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos h.Bpos (q_pos ..)) (sq_pos_of_ne_zero hx))
    (mul_nonneg (q_pos ..).le (sq_nonneg _))

lemma det_ne : (gShift p z σ B).det ≠ 0 := h.lorentz.det_ne

lemma raise_x :
    (gShift p z σ B)⁻¹ *ᵥ covX z = frameVec p z σ (P p (x z) / q p z) 0 := by
  refine ext_bil_right h.det_ne fun u => ?_
  rw [bil_raise_right h.det_ne, covX_dot, bil_gShift, gForm,
    θ_frameVec h.hx (dotProduct_zero _), dx_frameVec h.hx (dotProduct_zero _),
    δ_frameVec h.hx (dotProduct_zero _), dotProduct_zero]
  have c := div_mul_cancel₀ (P p (x z)) (q_pos p z).ne'
  rarith [c * (B * fderiv ℝ x z u), h.eq * (fderiv ℝ x z u)]

lemma raise_t :
    (gShift p z σ B)⁻¹ *ᵥ Pi.single 0 1 =
      frameVec p z (-B * A p (x z)) (σ * (A p (x z) / q p z)) ((q p z)⁻¹ • v p z) := by
  have hw : ang z ⬝ᵥ (q p z)⁻¹ • v p z = 0 := by rw [dotProduct_smul, ang_dot_v, smul_zero]
  refine ext_bil_right h.det_ne fun u => ?_
  rw [bil_raise_right h.det_ne, single_dotProduct, one_mul, time_eq_θ_δ h.hx p u,
    bil_gShift, gForm, θ_frameVec h.hx hw, dx_frameVec h.hx hw, δ_frameVec h.hx hw,
    dotProduct_smul, smul_eq_mul, ← mul_assoc (q p z), mul_inv_cancel₀ (q_pos ..).ne',
    dotProduct_comm]
  have k := div_mul_cancel₀ (A p (x z)) (q_pos p z).ne'
  rw [div_eq_mul_inv] at k
  simp only [div_eq_mul_inv]
  rarith [h.eq * (A p (x z) * (q p z)⁻¹ * θ p z u), k * (B * σ * fderiv ℝ x z u)]

lemma xx :
    bil (gShift p z σ B)⁻¹ (covX z) (covX z) = P p (x z) / q p z := by
  rw [bil, h.raise_x, covX_dot, dx_frameVec h.hx (dotProduct_zero _)]

lemma tx :
    bil (gShift p z σ B)⁻¹ (Pi.single 0 1) (covX z) = σ * (A p (x z) / q p z) := by
  rw [bil, h.raise_x, single_dotProduct, frameVec_time, dotProduct_zero, add_zero, one_mul,
    mul_comm]

lemma tt :
    (gShift p z σ B)⁻¹ 0 0 = ((v p z ⬝ᵥ v p z) - B * A p (x z) ^ 2) / q p z := by
  rw [← bil_single (gShift p z σ B)⁻¹, bil, h.raise_t, single_dotProduct, frameVec_time, dotProduct_smul,
    smul_eq_mul]
  simp only [div_eq_mul_inv]
  rarith

lemma sliced : Sliced (gShift p z σ B) := by
  refine ⟨h.lorentz, ?_⟩
  rw [h.tt, v_sq h.hx]
  refine div_neg_of_neg_of_pos ?_ (q_pos ..)
  have lb : 1 ≤ B * A p (x z) ^ 2 :=
    one_le_mul_of_one_le_of_one_le h.one_le (one_le_pow₀ (one_le_A ..))
  rarith [lb, sq_nonneg (μ p z), spinSq_lt h.small]

end ShiftOK

variable (hp : ‖p‖ < 1/100) (hz : x z ∈ band)
include hp hz

lemma sliced_g : Sliced (g p z) := (shiftOK hp hz).sliced

lemma det_g_ne : (g p z).det ≠ 0 := (shiftOK hp hz).det_ne

lemma raise_x :
    (g p z)⁻¹ *ᵥ covX z = frameVec p z (s p (x z)) (P p (x z) / q p z) 0 :=
  (shiftOK hp hz).raise_x

lemma g_xx : bil (g p z)⁻¹ (covX z) (covX z) = P p (x z) / q p z :=
  (shiftOK hp hz).xx

lemma g_tx :
    bil (g p z)⁻¹ (Pi.single 0 1) (covX z) = s p (x z) * (A p (x z) / q p z) :=
  (shiftOK hp hz).tx

lemma g_tt :
    (g p z)⁻¹ 0 0 = ((v p z ⬝ᵥ v p z) - b p (x z) * A p (x z) ^ 2) / q p z :=
  (shiftOK hp hz).tt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
