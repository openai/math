module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Haul
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrairieClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie.HaulProof

/-!
# Haul closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

theorem haulKit : HaulKit := by
  let := Dust.chartKit
  exact ⟨fun σ => (prairie σ).hauls⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
