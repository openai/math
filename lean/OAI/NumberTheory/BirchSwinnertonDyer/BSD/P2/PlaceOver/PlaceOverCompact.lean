module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOverDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-! Lightweight access to compactness of absolute place fibres. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

lemma PlaceOver.compactSpace (v : Place ℚ) : CompactSpace (PlaceOver v) := by
  infer_instance

attribute [instance] PlaceOver.compactSpace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
