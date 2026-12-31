module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Statement
import OAI.NumberTheory.Langlands.FiniteRS.GCD.Proof
import OAI.NumberTheory.Langlands.FiniteRS.InputClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure

/-! # GCD closure -/

public section
namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

theorem results (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] : Results K := by
  exact @results_core K _ _ _ _ _ crossingInput theory pairTheory

end OAI.NumberTheory.Langlands.FiniteRS.GCD
