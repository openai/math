module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Action

/-!
# Focusing on a correspondence

To authenticate the coefficient movement, we'll have a projector
reading (`Focused`) a rule given by the actual motion of coefficients
on each year.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications _root_.CategoryTheory Filter DG PIT Emission

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable [Serre.Available.{0}]
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}

/-- Projector correctly represents coefficient movement:
in each row, exactly the correct correspondence! -/
def Focused (P : Projector x y b) (W : Correspondences x y) : Prop :=
  ∀ᶠ i in x.U.f, ∃ h : P.scope.good i,
    ∀ c d f p g, (P.scope.foot i h).Sail c d f p g ↔ W i c d f p g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
