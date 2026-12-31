module

public import OAI.NumberTheory.Langlands.DG.Component
import OAI.NumberTheory.Langlands.DG.Cell.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

/-- Equivalences of diagrams are detected on vertices. -/
theorem isIso_of_atV {K : Shape} {D : DGCat} {f g : Diag K D}
    (α : f ⟶ g) (h : ∀ i, IsIso (atV α i)) : IsIso α :=
  Cell.pointwise α h

end OAI.NumberTheory.Langlands.DG
