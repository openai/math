module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A real functional on Lie for the elliptic differential

Also the fixed smooth circle bending.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Topology Filter

section
open Real
open scoped ContDiff

private def softclip (x : ℝ) : ℝ := x * smoothTransition (2 - 2 * x^2)

private lemma abs_softclip (x) : |softclip x| < 1 := by
  unfold softclip
  by_cases h : |x| < 1
  · rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg x) (smoothTransition.le_one _)).trans_lt h
  · have hh : 1 ≤ x^2 := by
      simpa using pow_le_pow_left₀ zero_le_one (not_lt.mp h) 2
    rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]
    exact zero_lt_one

/-- Odd smooth degree-one circle map (lift), zero near zero. -/
def bend (x : ℝ) : ℝ :=
  x - arcsin (softclip (sin (x * (2 * π)))) / (2 * π)


lemma bend_add_int (x : ℝ) (n : ℤ) : bend (x+n) = bend x + n := by
  unfold bend
  rw [add_mul, sin_add_int_mul_two_pi]
  ring

lemma bend_neg (x) : bend (-x) = -bend x := by
  unfold bend softclip
  rw [neg_mul, sin_neg, neg_sq, neg_mul, arcsin_neg]
  ring

lemma bend_contDiff : ContDiff ℝ ∞ bend := by
  have hc : ContDiff ℝ ∞ softclip :=
    contDiff_id.mul (smoothTransition.contDiff.comp (by fun_prop))
  have hr : ContDiff ℝ ∞ (arcsin ∘ softclip) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have h := abs_lt.mp (abs_softclip x)
    exact (contDiffAt_arcsin h.1.ne' h.2.ne).comp _ hc.contDiffAt
  exact contDiff_id.sub ((hr.comp (contDiff_sin.comp
    (contDiff_id.mul (contDiff_const (c := 2 * π))))).div_const _)


lemma bend_loc_zero : bend =ᶠ[𝓝 0] 0 := by
  have hh : ∀ᶠ y in 𝓝 0, arcsin (softclip (sin y)) = y := by
    have h : Continuous (fun y ↦ 2 - 2 * sin y ^ 2) := by fun_prop
    filter_upwards [Icc_mem_nhds (neg_neg_of_pos (show 0 < π/2 by positivity))
        (show 0 < π/2 by positivity),
      (h.tendsto 0).eventually (le_mem_nhds (a := 1) (by norm_num))] with y hy he
    rw [softclip, smoothTransition.one_of_one_le he, mul_one, arcsin_sin hy.1 hy.2]
  have ht : Tendsto (fun x ↦ x * (2 * π)) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id'.mul (continuous_const (y := 2 * π))).tendsto 0
  filter_upwards [ht.eventually hh] with x hx
  change bend x = 0
  rw [bend, hx, mul_div_cancel_right₀ _ (by positivity), sub_self]

lemma bend_zero : bend 0 = 0 := bend_loc_zero.eq_of_nhds
lemma bend_int (n : ℤ) : bend n = n := by simpa [bend_zero] using bend_add_int 0 n

end

open _root_.Matrix Matrix Module

variable (E : EC ℚ)


/-- Real linear functional with the given luff row as periods. -/
def sheer : (E.cofShape → ℤ) →+ Dual ℝ (E.LieOver ℂ) where
  toFun y :=
    { toFun := fun z ↦ (Int.castRingHom ℝ ∘ (y ᵥ* E.luff)) ⬝ᵥ E.perFrame.equivFun z
      map_add' := by simp
      map_smul' := by simp }
  map_zero' := by
    ext z
    simp [Function.comp_def]
  map_add' y y' := by
    ext z
    have h : Int.castRingHom ℝ ∘ ((y+y') ᵥ* E.luff) =
        (Int.castRingHom ℝ ∘ (y ᵥ* E.luff)) + Int.castRingHom ℝ ∘ (y' ᵥ* E.luff) := by
      ext; simp [add_vecMul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, h, add_dotProduct]

lemma sheer_perZ (y x) :
    E.sheer y (E.perZ x) = ((y ⬝ᵥ E.luff *ᵥ x : ℤ) : ℝ) := by
  rw [dotProduct_mulVec]
  change _ ⬝ᵥ E.perFrame.equivFun (E.perZ x) = Int.castRingHom ℝ _
  rw [RingHom.map_dotProduct]
  exact congrArg _ (funext fun i ↦ E.perFrame_repr_perZ x i)


lemma sheer_ne_zero {y} (hy : y ≠ 0) : E.sheer y ≠ 0 := by
  intro h
  apply hy
  ext i
  have a := E.sheer_perZ y (E.luff *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, E.luff_mul_self, neg_mulVec, one_mulVec,
    dotProduct_neg, dotProduct_single_one, h] at a
  simpa using a.symm

lemma sheer_conj (y z) :
    E.sheer y (Complex.conjAe.restrictScalars ℚ • z) =
      -E.sheer (E.cof.conj *ᵥ y) z := by
  suffices (E.sheer y).comp E.lieMirror = -E.sheer (E.cof.conj *ᵥ y) from
    (E.lieMirror_apply z ▸ LinearMap.congr_fun this z)
  apply E.perZ_ext_real
  intro x
  rw [LinearMap.comp_apply, GS.lieMirror_apply, ← GS.perZ_cof_conj,
    sheer_perZ, LinearMap.neg_apply, sheer_perZ]
  have h := congrArg (· * E.cof.conj) E.luff_conj
  rw [Matrix.mul_assoc, E.cof.conj_mul_conj, Matrix.mul_one, Matrix.neg_mul] at h
  rw [← vecMul_transpose _ y, ← dotProduct_mulVec, mulVec_mulVec _ _ E.luff,
    h, neg_mulVec, dotProduct_neg, Int.cast_neg, neg_neg, mulVec_mulVec]


lemma bend_sheer_add_perZ (y z x) :
    bend (E.sheer y (z + E.perZ x)) =
      bend (E.sheer y z) + ((y ⬝ᵥ E.luff *ᵥ x : ℤ) : ℝ) := by
  rw [map_add, sheer_perZ, bend_add_int]

lemma bend_sheer_perZ (y x) :
    bend (E.sheer y (E.perZ x)) = ((y ⬝ᵥ E.luff *ᵥ x : ℤ) : ℝ) := by
  rw [sheer_perZ, bend_int]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
