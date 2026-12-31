module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Recore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin.Backer.RecoreStep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FlorinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

theorem florinPorchLaw : FlorinPorchLaw := by
  let := Dust.chartKit
  constructor
  intros
  apply Florin.Backer.recore
  exact Florin.backer ‹_› ‹_›

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
