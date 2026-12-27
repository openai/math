module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.Pad

/-! Access to the padding primitives. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads
open P2

variable (p : Seam) (L : ℝ)

theorem unitPad_eq : unitPad p L = p.padUpper 1 L := by
  rfl

theorem unitStop_eq : unitStop p L = p.padBound 1 L - 1 := by
  rfl

theorem unitPair_eq : unitPair p = p.allow 1 := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads
