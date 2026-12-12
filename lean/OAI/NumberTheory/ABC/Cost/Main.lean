module

public import OAI.NumberTheory.ABC.Cost.FinalAssembly
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.Cost.UpperRecovery
import OAI.NumberTheory.ABC.Cost.StackBoundApply
import OAI.NumberTheory.ABC.Cost.MarkedResult
import OAI.NumberTheory.ABC.Cost.TailResult
import OAI.NumberTheory.ABC.Cost.RestoreResult
import OAI.NumberTheory.ABC.Cost.FocusResult

/-!
# Price obstruction (ABC §§9–12)

Statement: `ABC.Cost.Data`.
Assembly by component interfaces: `ABC.Cost.FinalAssembly`.
Here we discharge those interfaces.
-/

namespace OAI.NumberTheory.ABC.Cost

/-- Price with menu and recovery. -/
public theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
(Lemma `lem:price-jump` for effective abc in stack form). -/
public theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible (`assembly:impossible`). -/
public theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end OAI.NumberTheory.ABC.Cost
