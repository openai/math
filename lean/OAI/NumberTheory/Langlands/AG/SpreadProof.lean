module

public import OAI.NumberTheory.Langlands.AG.SpreadProper
import OAI.NumberTheory.Langlands.AG.Ultralim.Spread
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Proper spreads out -/

namespace OAI.NumberTheory.Langlands.AG

public theorem proveSpreadProper [AffineSpreadLaw] : SpreadProper where
  proper := by
    intro k _ ι _ _ _ s L π h i X f hf Y a g sq hg
    have hv : ValuativeExistence g := hg.universallyClosed.valuativeExistence
      hg.finiteType.locallyFiniteType.representable
    filter_upwards [Ultralim.spreads h hf sq hv,
      AffineSpreadLaw.separated h hf sq hg.separated] with j hj hj'
    intro e Z b r sq'
    have hr := hf.base sq'
    exact ⟨hr.finiteType, hj' e sq', ValuativeExistence.universallyClosed (hj e sq') hr.quasiCompact⟩

end OAI.NumberTheory.Langlands.AG
