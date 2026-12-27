module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Compression


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] {L : C} {ι : Type} [Fintype ι]

/-- Two-interval injectivity by rescaling, for a filtered system. -/
theorem Steps.injects [LengthInf C] (R : Steps ι L)
    (h : 7 ≤ Fintype.card ι) (hr : R.Regular) (hs : R.CanScale) : R.Injects := by
  exact R.injects_impl h hr hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
