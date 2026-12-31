module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.TowLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw

/-! Towing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications

theorem TowLaw.proved : TowLaw := by
  exact @TowLaw.proof Emission.Years.SummerLaw.proved PIT.Rollout.tools

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
