module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionGroupCriterion

/-!
# Commuting meridians/right twists
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {n k m : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

lemma commuteMeridians {N : Matrix n n ℂ} {P R : Matrix n k ℂ}
    {a : ℂ} {g : Matrix k k ℂ}
    (h : Commute (fromBlocks N P 0 1) (fromBlocks (a • 1) R 0 g))
    (L : Matrix m n ℂ) (l : L * N = L) :
    L * P * g = a • (L * P) := by
  have e := h.eq
  simp only [fromBlocks_multiply,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_one] at e
  replace e := congrArg (L * ·) (fromBlocks_inj.mp e).2.1
  rw [Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,l,
    add_comm (L * R), add_left_inj,← Matrix.mul_assoc,Matrix.mul_smul] at e
  exact e
