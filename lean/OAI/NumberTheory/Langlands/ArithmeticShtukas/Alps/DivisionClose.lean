module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Division
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Blur
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! # Horizontal residue test: close office -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

public theorem divisionKit : DivisionKit := by
  exact @divisionKit_open PIT.openWater PIT.harborCore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
