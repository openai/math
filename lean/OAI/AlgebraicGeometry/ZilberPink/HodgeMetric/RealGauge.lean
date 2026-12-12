module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.MonodromyGradings
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HomogeneousNilpotentOrbits
import Mathlib.Analysis.Matrix.Order
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.LinearAlgebra

/-- A Hodge metric orthonormalizer. -/
@[expose] def Reads (P : Pairing n) (F : Filtration n) (D : GL n ℂ) : Prop :=
  D.valᴴ * P.H F * D.val = 1

@[expose] def complexify : GL n ℝ →* GL n ℂ :=
  GeneralLinearGroup.map (algebraMap ℝ ℂ)

private lemma real_H {P : Pairing n} {F : Filtration n} {w : ℤ}
    (h : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P w F) (s : P.Qᵀ = ((-1 : ℂ)^w) • P.Q) :
    entrywiseConj (P.H F) = P.H F := by
  have e : entrywiseConj P.Q = ((-1 : ℂ)^w) • P.Q := by
    rw [← s,← P.herm.eq]
    nth_rw 1 [P.herm.eq]
    rfl
  refine h.1.ext_gr_right fun p _ => ?_
  have hp := congrArg entrywiseConj (h.1.C_mul_gr (w - p))
  rw [map_mul,entrywiseConj_smul,h.conj_gradedProjector,sub_sub_cancel] at hp
  rw [Pairing.H,map_mul,e,mul_assoc,hp,mul_assoc,h.1.C_mul_gr,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_smul]
  congr 1
  simp only [Complex.star_def,map_zpow₀,map_neg,map_one]
  rw [show w-p = p-w+2*(w-p) by omega,zpow_add₀ (by simp),_root_.zpow_mul]
  norm_num
  rw [← zpow_add₀ (by simp)]
  ring_nf

open scoped MatrixOrder ComplexOrder in
lemma exists_real {P : Pairing n} {F : Filtration n} {w : ℤ}
    (h : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P w F) (s : P.Qᵀ = ((-1 : ℂ)^w) • P.Q) :
    ∃ D : GL n ℝ, Reads P F (complexify D) := by
  let S := CFC.sqrt (P.H F)
  have pos : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have sq : S * S = P.H F := by
    rw [← pow_two,CFC.sq_sqrt _ h.1.posDef.posSemidef.nonneg]
  have u : IsUnit S := by
    have hu := h.1.posDef.isUnit
    rw [← sq] at hu
    rw [isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at hu
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact hu.1
  have fr : entrywiseConj S = S := by
    symm
    apply CFC.sqrt_unique
    · rw [← map_mul,sq,real_H h s]
    · change 0 ≤ Sᴴᵀ
      rw [pos.1.eq]
      exact pos.transpose.nonneg
  let R := S.map Complex.re
  have r : R.map (algebraMap ℝ ℂ) = S := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun fr i) j)
  have ru : IsUnit R := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro e
    apply ((isUnit_iff_isUnit_det _).mp u).ne_zero
    rw [← r]
    change ((algebraMap ℝ ℂ).mapMatrix R).det = 0
    rw [← (algebraMap ℝ ℂ).map_det,e,map_zero]
  refine ⟨ru.unit⁻¹,?_⟩
  rw [map_inv,show complexify ru.unit = u.unit from Units.ext r]
  have e : P.H F = u.unit.valᴴ * u.unit.val := by rw [IsUnit.unit_spec,pos.1.eq,sq]
  rw [Reads,e, ← mul_assoc, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one,
    one_mul,Units.mul_inv]

lemma gauge_reads (b : NearbyMark B) {V : PeriodVariation B n} (hv : V.Good) (y : B.D.Mark) (t : ℝ) :
    Reads V.vine.pair (V.F (b.seat y (logRay t))) (complexify (gauge b V y t)) :=
  Classical.epsilon_spec (exists_real (hv.vine_anti _) hv.vine_sign)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
