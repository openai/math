module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base)

lemma krullDim_eq_one : Order.krullDim B.X = 1 :=
  B.X.topologicalKrullDim_eq.symm.trans B.dim

/-- Absolute degree as a ℚ-valued homomorphism. -/
def degQ : B.X.Pic →+ ℚ :=
  .mk' (fun L => (B.absDeg L : ℚ)) (by
    intros
    simp only [absDeg, Scheme.Pic.degree_add _ B.krullDim_eq_one.le, mul_add, Int.cast_add])

lemma absDeg_rat (L : B.X.Pic) : (B.absDeg L : ℚ) = B.degQ L := rfl

lemma degQ_pic (L : B.X.Line) :
    B.degQ (B.X.pic L) = (B.deg : ℚ) * L.degree B.π := by
  rw [← absDeg_rat, absDeg, Scheme.Pic.degree_pic, Int.cast_mul, Int.cast_natCast]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
