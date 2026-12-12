module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Polarization of the Legendre family

A frame with conjugate columns diagonalizes the Hermitian pairing.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence.IteratedPeriods

def alt (R : Type) [CommRing R] : Square R :=
  !![0, 1; -1, 0]

def grade : Ix → ℤ := ![1,0]

lemma alt_unit (R : Type) [CommRing R] : IsUnit (alt R) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [alt]

lemma alt_trans (P : Sq) : Pᵀ * alt ℂ * P = P.det • alt ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

lemma alt_map {R : Type} [CommRing R] (f : R →+* ℂ) : (alt R).map f = alt ℂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alt]

def pair (b : ℝ) (hb : b ≠ 0) : Pairing Ix where
  L := 1
  Q := (b * Complex.I) • alt ℂ
  herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alt]
  isUnit := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [alt, hb]

def frame (P : Sq) : Sq := of fun i => ![P i 0, conj (P i 0)]

lemma cross (P : Sq) :
    conj (P 0 0) * P 1 0 - P 0 0 * conj (P 1 0) = (2*test P)*Complex.I := by
  simpa [test, Complex.mul_im] using Complex.sub_conj (conj (P 0 0) * P 1 0)

lemma frame_unit (P : Sq) (h : test P ≠ 0) : IsUnit (frame P) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  change IsUnit (P 0 0 * conj (P 1 0) - conj (P 0 0) * P 1 0)
  rw [← neg_sub, cross]
  simp [h]

lemma frame_diag (P : Sq) :
    (frame P)ᴴ * alt ℂ * frame P = (-(2*test P)*Complex.I) • standardPairingMatrix grade := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, mul_apply, Fin.sum_univ_two, alt, standardPairingMatrix, grade]
  · linear_combination cross P
  · ring
  · ring
  · linear_combination -cross P

lemma frame_push (P : GL Ix ℂ) (r : ℂ)
    (u : IsUnit (r • frame P.val)) :
    push (r • frame P.val) (standardFiltration grade) = push P.val (standardFiltration grade) := by
  have h : ShiftGE grade grade 0 ((P⁻¹).val * (r • frame P.val)) := by
    rw [Matrix.mul_smul]
    refine ShiftGE.smul ?_ _
    intro i j l
    fin_cases i <;> fin_cases j <;> norm_num [grade] at l
    change ((P⁻¹).val * P.val) 1 0 = 0
    rw [Units.inv_mul]; rfl
  have f := OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE (((P⁻¹).isUnit).mul u) h
  simpa only [← push_mul, ← mul_assoc, Units.mul_inv, one_mul]
    using congrArg (push P.val) f

lemma frame_swap (P : Sq) (r : ℝ) (v : Ix → ℂ) :
    star (((r : ℂ) • frame P) *ᵥ v) =
      ((r : ℂ) • frame P) *ᵥ ![conj (v 1), conj (v 0)] := by
  funext i
  simp [frame, mulVec, dotProduct, Fin.sum_univ_two, add_comm]

lemma anti (P : GL Ix ℂ) (b : ℝ) (hb : b ≠ 0) (h : 0 < b * test P.val) :
    Antipodal (pair b hb) 1 (push P.val (standardFiltration grade)) := by
  let r := (Real.sqrt (2 * (b * test P.val)))⁻¹
  have rn : (r : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) h))).ne'
  have u : IsUnit ((r : ℂ) • frame P.val) :=
    (frame_unit _ (right_ne_zero_of_mul h.ne')).smul (Units.mk0 _ rn)
  have f : PolarizedFlagFrame (pair b hb) (push P.val (standardFiltration grade)) grade ((r : ℂ) • frame P.val) := {
    isUnit := u
    step i := by
      change grade i ∈ Finset.Icc (-1) 1
      fin_cases i <;> decide
    push := frame_push P _ u
    diag := by
      simp only [pair, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, frame_diag, smul_smul]
      have one : (r : ℂ)^2 * (2 * (b * (test P.val : ℂ))) = 1 := by
        exact_mod_cast (show r^2 * (2 * (b * test P.val)) = 1 from by
          rw [show r^2 = (2 * (b * test P.val))⁻¹ from by
                unfold r; rw [inv_pow, Real.sq_sqrt (by positivity)],
            inv_mul_cancel₀ (by positivity)])
      convert one_smul ℂ _ using 2
      linear_combination one - (r : ℂ)^2 * (2 * (b * (test P.val : ℂ))) * Complex.I_sq
  }
  apply (OAI.NumberTheory.Transcendence.IteratedPeriods.antipodal_iff_conjugateFiltration_eq f).mpr
  rw [← f.push]
  ext t v
  obtain ⟨x,rfl⟩ := mat_surj u v
  rw [Groups.mem_conjSub, frame_swap, mulVec_mem_push_iff u, mulVec_mem_push_iff u]
  simp [OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.mem_standardFiltration, Fin.forall_fin_two, grade, and_comm]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable {X : Panel 2 (line E).H Ix}

lemma common (h : IsLegendre X) (s t) :
    0 < test (X.P s).val * test (X.P t).val := by
  let f (u) := test (X.P s).val * test (X.P u).val
  have c : Continuous f := by
    have := h.sound.cont
    unfold f test
    fun_prop
  by_contra! hn
  obtain ⟨u,-,hu⟩ := isPreconnected_univ.intermediate_value₂
    (Set.mem_univ t) (Set.mem_univ s) c.continuousOn continuousOn_const hn (mul_self_nonneg _)
  exact mul_ne_zero (h.orient s) (h.orient u) hu

public lemma IsLegendre.coeff (h : IsLegendre X) (m : Moderate X.P) :
    ∃ V : Coeff (line E).H Ix, V.Good ∧ V.toArithmeticSystem = X.toArithmeticSystem ∧ V.P = X.P ∧
      V.w = 1 ∧ V.grade = ![1,0] := by
  let t := (line E).H.zero
  let b := test (X.P t).val
  have hb : b ≠ 0 := h.orient t
  let V : Coeff (line E).H Ix := {
    toArithmeticSystem := X.toArithmeticSystem
    w := 1
    grade := grade
    P := X.P
    B := pair b hb
    J := (alt_unit _).unit
    c := Units.mk0 ((b * Complex.I) * (X.P t).val.det)
      (mul_ne_zero (mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero) (X.P t).det_ne_zero)
    omega := X.conn }
  refine ⟨V, ?_, rfl, rfl, rfl, rfl⟩
  exact {
    P_eq := X.P_eq
    anti s := anti (X.P s) b hb (common h t s)
    sign := by
      change (pair b hb).Qᵀ = ((-1 : ℂ) ^ (1 : ℤ)) • (pair b hb).Q
      ext i j; fin_cases i <;> fin_cases j <;> simp [pair, alt]
    pol s := by
      change (X.P s).valᵀ * ((b * Complex.I) • alt ℂ) * (X.P s).val =
        ((b * Complex.I) * (X.P t).val.det) • (alt _).map _
      rw [Matrix.mul_smul, Matrix.smul_mul, alt_trans, smul_smul, h.det s t, alt_map]
    integral := h.integral
    bettiIntegral := h.betti
    fits := h.sound.conn
    griff i j l := by
      change grade i < grade j - 1 at l
      fin_cases i <;> fin_cases j <;> norm_num [grade] at l
    moderate := m
  }

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
