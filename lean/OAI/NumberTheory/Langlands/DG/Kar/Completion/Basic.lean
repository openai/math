module

public import OAI.NumberTheory.Langlands.DG.Morita
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open CategoryTheory Limits


/-- Enhanced idempotent completion of a stable DG category,
by completedness and the homotopy-category criterion.
(The source needn't already be completed!) -/
structure Completion {C D : DGCat.{0}} (i : Strict C D) : Prop where
  stable : Stable D
  complete : IsIdempotentComplete D.Obj
  qff : i.QFF
  dense : ∀ Y : D.Obj, ∃ X, Nonempty (Retract Y (i.obj X))

end Kar
end OAI.NumberTheory.Langlands.DG
