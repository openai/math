module

public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Abstract cost rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]

/-- Rules for a projection cost in **total** units. -/
structure CostRules (v : ∀ {A B : Row C}, A.Proj B → ℝ) : Prop where
  submod (A : Row C) : Row.Proj.Submodular (X := A) v
  subadd (A : Row C) : Row.Proj.Subadditive (X := A) v
  refl (A : Row C) : v (.refl A) = 0
  nonneg {A B : Row C} (p : A.Proj B) : 0 ≤ v p
  sum {A B D E : Row C} (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E) :
    v (p.sum q h k) = v p + v q
  mul {A B D E : Row C} (p : A.Proj D) (q : B.Proj E) :
    v (p.mul q) = E.dim * v p + D.dim * v q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
