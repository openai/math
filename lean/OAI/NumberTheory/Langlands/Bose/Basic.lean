module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Affine endpoints for placed measurements

An endpoint `e : AffineEnd E` consists of a position and fee. Its value at
a momentum vector is `aff e`. In date order, cf. Paper I §Y (Scalar pressure)
and Paper VII `wave-measurements` §Bose prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open scoped RealInnerProductSpace

abbrev AffineEnd (E : Type*) := E × ℝ

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

def aff (e : AffineEnd E) (x : E) : ℝ := ⟪e.1, x⟫ + e.2

@[simp] theorem aff_zero (e : AffineEnd E) : aff e 0 = e.2 := by simp [aff]

@[simp] theorem zero_aff (x : E) : aff 0 x = 0 := by simp [aff]

@[simp] theorem aff_add (e d : AffineEnd E) (x : E) :
    aff (e + d) x = aff e x + aff d x := by
  simp only [aff, Prod.fst_add, Prod.snd_add, inner_add_left]
  exact add_add_add_comm _ _ _ _

end OAI.NumberTheory.Langlands.Bose
