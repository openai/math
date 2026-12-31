module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.NumberTheory.Langlands.AF.Rank
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox

/-! # Geometry input for RC -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections BoxAc

variable {N J M : Ac.{0}} {R : Arith} [R.NeutralTensor]

/-- The rectangle tensor interpretation. -/
def rect [Tensor M] (i : AF N M) (j : AF J M) : AF (cat N J) M :=
  BoxAc.lift ((tensorBi M).pre i j)

variable [Tensor N] [Tensor M] [Abel M] [Measured M]

/-- Approximate the cut by PP formulas in a rectangle, after battery. -/
def Separate (m : TFun N M) {X : N} (p : Sb (m X)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (B : M) (q : Sb (m X ⊗ₒ B)),
      (len M).sbDist ((tRight B).sub p) q < ε * len M B ∧
      (rect m.toAF (AF.id M)).Approximable (X := box N M X B) q

variable [Abel N] [Measured N] {m : TFun N M}

/-- Geometry input at the old arithmetic. -/
structure OldSat (c : Corner R m) : Prop where
  collision : c.Collides
  dense {X : N} (p : Sb (m X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Sb (m X), (len M).sbDist p q < ε ∧
      c.IsRational q ∧ Separate m q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

