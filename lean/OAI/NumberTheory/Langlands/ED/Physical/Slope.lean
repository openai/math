module

public import OAI.NumberTheory.Langlands.ED.Physical.Torches
public import OAI.NumberTheory.Langlands.ED.Rect

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d : Type}

lemma edge_quad {P : MP d} (h : Rect P) (x y : d → ℂ) :
    Rect (edge x y P) ∧
    ∀ W t, P (W + t • (-(dir x y + dir y x))) =
      P W + t * edge x y P W + t^2 * dxy x y (dxy y x P) W := by
  constructor
  · simpa only [edge,neg_one_smul] using ((h.deriv x y).add (h.deriv y x)).smul (-1)
  · intro W t
    rw [smul_neg, ← neg_smul, smul_add, ← add_assoc,h.two_lines]
    simp only [edge,Pi.neg_apply,Pi.add_apply]
    ring

end OAI.NumberTheory.Langlands.ED.Physical
