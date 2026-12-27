module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal.Subdivision


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable [Preadditive C] {X : Slice p C}

/-- Systems in a preadditive category satisfying the slice laws
(in particular clipping and support) satisfy the subdivision axiom. -/
theorem Laws.subdivision (l : X.Laws) : Subdivision l.system := by
  exact Internal.subdivision l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
