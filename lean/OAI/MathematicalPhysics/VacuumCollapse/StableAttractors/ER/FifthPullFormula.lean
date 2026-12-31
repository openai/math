module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen

/-!
# Complex pullback: action and entries

Connects the real-plus-imaginary description
to explicit component formulas used with polarization calculations.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

lemma pullSymℂ_mm (A B : Mat 4) (v : Ten ℂ) :
    pullSymℂ (A.mm B) v = pullSymℂ B (pullSymℂ A v) := by
  funext i
  apply Complex.ext <;> simp only [pullSymℂ_re, pullSymℂ_im, pullSym_mm]

lemma pullSymℂ_one (v : Ten ℂ) : pullSymℂ (Mat.one 4) v = v := by
  funext i
  apply Complex.ext <;> simp only [pullSymℂ_re, pullSymℂ_im, pullSym_one]

lemma unpack_pullSymℂ (A : Mat 4) (v : Ten ℂ) (i j : Fin 4) :
    unpack (pullSymℂ A v) i j = ∑ k, ∑ l, A k i * (A l j : ℂ) * unpack v k l := by
  have hu (w : Ten ℝ) : pullSym A w s(i, j) = Mat.pull (unpack w) A i j :=
    congrFun (congrFun (unpack_pullSym A w) i) j
  apply Complex.ext <;>
    simp only [unpack, pullSymℂ_re, pullSymℂ_im, hu, Mat.pull, Mat.mm, Mat.tp,
      Finset.mul_sum, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pullSymℂ_pack (A : Mat 4) (v : Ten ℂ) :
    pullSymℂ A v = pack fun i j => ∑ k, ∑ l, A k i * (A l j : ℂ) * unpack v k l :=
  (pack_unpack _).symm.trans (congrArg pack (funext fun i => funext (unpack_pullSymℂ A v i)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
