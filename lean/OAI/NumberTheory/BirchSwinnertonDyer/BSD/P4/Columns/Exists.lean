module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Tail

/-!
# Integral arch columns
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

/-- Pulse existence. -/
public theorem mill_low (R : P2.Realization) [R.World] (C : Coeff) (h : C.IsLow) :
    Nonempty (Mill C R.plot R.sWire) := by
  exact mill_primary R C h.isPrimary

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
