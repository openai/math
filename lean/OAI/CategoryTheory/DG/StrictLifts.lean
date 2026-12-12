import OAI.CategoryTheory.DG.LabelledComparison
import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.SectionLabels

/-!
The criterion requires strict lifts to exist and any two small diagrams of lifts to be joined by a
zigzag of natural transformations.
-/

/-! Rectifying a low diagram with rigid operations to singletons. For sparse J (blank slices
homotopy-discrete). -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

def SplitDiagram.CoherentUnary (P : SplitDiagram J MarkedDG) : Prop :=
  ∀ ⦃x y : J⦄ {f : x ⟶ y} (h : Active f), (∃! _ : Slot y, True) → MarkedDG.CoherentEnd (P.map h)

def StrictLiftContractibility : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] [HasProjections J], AsphericNullary J →
  ∀ P : SplitDiagram J MarkedDG, P.Strong → P.CoherentUnary → DiagramConnected (StrictLifts P)

end

end OAI.CategoryTheory.DG
