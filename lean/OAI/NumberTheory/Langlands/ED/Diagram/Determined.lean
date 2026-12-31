module

public import OAI.NumberTheory.Langlands.ED.Diagram.EMeterDefs
public import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Diagrams with endomorphisms determined at the origin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


def Determined {C : Ac} (A : Diagram d C) : Prop :=
  ∀ ⦃f g⦄, A.Natural A Set.univ f → A.Natural A Set.univ g → f 0 = g 0 → f = g

theorem Natural.univ {C : Ac} {A B : Diagram d C} {f} (hf : A.Natural B Set.univ f)
    {W V} (a : Division.Arrow W V) :
    A.map a ≫ₐ f V = f W ≫ₐ B.map a := hf trivial trivial _

end OAI.NumberTheory.Langlands.ED.Diagram
