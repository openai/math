module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.FinitePulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Finite

/-!
# Finite-place columns
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Common

/-- Pulse existence at finite focus. -/
public theorem finitePulse (R : P2.Realization) [R.World] (x : ℝ)
    {Y : GS ℚ} [Y.IsSplitSemiAV] {a : BSD.Shape} (M : OneMotive Y a) :
    HasFinitePulse M R.plot (R.sWire x) := by
  exact finitePulse_impl R x M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
