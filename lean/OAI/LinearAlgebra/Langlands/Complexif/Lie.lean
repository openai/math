module

public import OAI.LinearAlgebra.Langlands.Complexif.ComplexificationBasic
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel

/-!
# Lie algebra complexification
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands.Complexif

variable {E : Type*} [LieRing E]

instance : Bracket (Complexif E) (Complexif E) where
  bracket x y := ⟨⁅x.re, y.re⁆ - ⁅x.im, y.im⁆, ⁅x.re, y.im⁆ + ⁅x.im, y.re⁆⟩

@[simp]
lemma lie_re (x y : Complexif E) : (⁅x, y⁆).re = ⁅x.re, y.re⁆ - ⁅x.im, y.im⁆ := rfl

@[simp]
lemma lie_im (x y : Complexif E) : (⁅x, y⁆).im = ⁅x.re, y.im⁆ + ⁅x.im, y.re⁆ := rfl

instance : LieRing (Complexif E) where
  add_lie x y z := by ext <;> simp only [lie_re, lie_im, add_re, add_im, add_lie] <;> abel
  lie_add x y z := by ext <;> simp only [lie_re, lie_im, add_re, add_im, lie_add] <;> abel
  lie_self x := by
    ext
    · simp
    · rw [lie_im, zero_im, ← lie_skew, neg_add_cancel]
  leibniz_lie x y z := by
    ext <;>
      simp only [lie_re, lie_im, add_re, add_im, lie_add, add_lie, lie_sub, sub_lie,
        leibniz_lie x.re y.re, leibniz_lie x.re y.im,
        leibniz_lie x.im y.re, leibniz_lie x.im y.im] <;>
      abel

variable [LieAlgebra ℝ E]

instance : LieAlgebra ℂ (Complexif E) where
  lie_smul t x y := by
    ext <;>
      simp only [lie_re, lie_im, smul_re, smul_im, lie_add, lie_sub, lie_smul, smul_add, smul_sub] <;>
      abel

instance : LieAlgebra ℝ (Complexif E) where
  lie_smul t x y := by
    simpa only [Complex.coe_smul] using lie_smul (t : ℂ) x y

lemma incl_lie (x y : E) : incl ⁅x, y⁆ = ⁅incl x, incl y⁆ := by ext <;> simp

lemma conj_lie (x y : Complexif E) : conj ⁅x, y⁆ = ⁅conj x, conj y⁆ := by
  ext
  · simp
  · simp [add_comm]

end OAI.LinearAlgebra.Langlands.Complexif
