module

public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.UnramifiedComparison.Unramified
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.NumberTheory.Langlands.HTFrameAPI
public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.ArithmeticGeometry.Langlands.CompleteUnramMap
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.NumberTheory.Langlands.LubinTower
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Conclusion
import OAI.ArithmeticGeometry.Langlands.Lubin.Construct
import OAI.ArithmeticGeometry.Langlands.Lang.Conclusion

/-!
# Local avatar theorems
-/

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open NumberTheory.Langlands
open Module WeilDegree

variable [PeriodRings]
variable {p : ℕ} [Fact p.Prime]

lemma phi_pow (n : ℕ) (x : Lubin.Cris p) :
    ((BCris.phi p ^ n).toLinearMap.baseChange (QpBar p)) x =
      (Lubin.phi p ^ n) x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero]
    change LinearMap.id.baseChange _ x = x
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (((BCris.phi p ^ n).toLinearMap.comp (BCris.phi p).toLinearMap).baseChange _ x) = _
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ih]
    rfl

variable [LocalWDData] [PeriodRingFacts] [LocalWDCrisAPI]

theorem matrixCriterion : MatrixCriterion where
  of_frame {K} _ _ _ {p} _ {hp} {ι} _ _ {X} {b} {A} {_} F hg := by
    let u := algebraMap (QpBar p) (Lubin.Cris p)
    have hdeg : absResDegree K = resDegree ℚ_[p] K := by subst p; rfl
    let φ := Lubin.phi p ^ resDegree ℚ_[p] K
    have hz : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      apply mt (congrArg u)
      rw [map_zero, RingHom.map_det]
      change (A.map u).det ≠ 0
      intro h
      have hh : IsUnit (F.Y.map φ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (F.isUnit.map φ.toRingEquiv.toRingHom.mapMatrix)
      rw [F.frob, Matrix.det_mul, h, mul_zero] at hh
      exact not_isUnit_zero hh
    obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hz
    obtain ⟨hu, c, he⟩ := (hg.localWDCris (pClosure K p hp) (isometry_pClosure K p hp)).of_matrix
      b F.Y F.isUnit (fun g => F.galois g) B (by
        rw [hdeg, funext (phi_pow _), F.frob, mul_assoc, ← Matrix.map_mul, hB]
        rw [Matrix.map_one, mul_one] <;> first | exact map_zero _ | exact map_one _)
    refine ⟨hu.1, c, fun v hv => ?_⟩
    let w := frob (LocalWeil K)
    have hin : w⁻¹ * v ∈ inertia (LocalWeil K) := by
      change deg v = 1 at hv
      change deg (w⁻¹ * v) = 0
      simp [hv, w]
    have hv' : X.localWD.r.ρ v = X.localWD.r.ρ w := by
      have hv'' : X.localWD.r.ρ (w⁻¹ * v) = 1 := hu.2 hin
      calc
        _ = X.localWD.r.ρ (w * (w⁻¹ * v)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, hv'', mul_one]
    have hm : X.localWD.r.toMatrix c v = B := by
      rw [FRep.toMatrix_apply, hv']
      exact he
    exact (left_inv_eq_right_inv hB (by rw [← hm, ← map_mul, mul_inv_cancel, map_one])).symm

variable [CompleteUnramMap] [GeoFrameAPI]

attribute [local instance] Lang.hasModels matrixCriterion

public theorem proofUnram : UnramifiedComparison := unramifiedComparison

public theorem proofAvatar [FF.Theory] [FF.Theta] [PeriodRealization]
    [LubinLaw] [LocalReciprocity] [LocalWDTheory] [GeoAPI] [GeoInertiaAPI] :
    LocalAvatar := by
  let := Lubin.rawPeriods
  exact localAvatar

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
