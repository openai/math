module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PadderDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PadderCore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Pointwise smooth padding mechanism with quantitative estimates on every level. -/
theorem nonempty_padder {a b C : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hb : 1 / 2 < b) (hc : 1 ≤ C) : Nonempty (Padder a b C) := by
  exact nonempty_padder_core ha ha' hb hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
