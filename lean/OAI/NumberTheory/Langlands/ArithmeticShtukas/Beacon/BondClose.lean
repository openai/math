module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Bond
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! # Closing the bond obligation -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open LatticeModifications

theorem bond : Cleaver.BondLaw := by
  have := DG.moritaLaw
  exact bondLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
