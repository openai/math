module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrairieClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie.DryProof
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# Palisade II: activate Drydock
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

theorem drydockKit : DrydockKit := by
  let := Dust.chartKit
  exact ⟨fun σ => (prairie σ).dock⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
