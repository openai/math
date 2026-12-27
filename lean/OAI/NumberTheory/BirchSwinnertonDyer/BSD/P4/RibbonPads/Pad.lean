module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl

/-!
# Unit padding primitives

Thin non-exposed wrappers around the panel construction; we will renormalize
to give homogeneous padding and allowances for spoke widths.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads
open P2

/-- Pad of forward mass one, with support outside |t|≤L. -/
noncomputable def unitPad (p : Seam) (L : ℝ) : Seam := by
  exact p.padUpper 1 L

/-- Time support upper endpoint for unitPad. -/
noncomputable def unitStop (p : Seam) (L : ℝ) : ℝ := by
  exact p.padBound 1 L - 1

/-- A switch pair with total forward mass ≤ 1. -/
noncomputable def unitPair (p : Seam) : SwitchPair Seam := by
  exact p.allow 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads
