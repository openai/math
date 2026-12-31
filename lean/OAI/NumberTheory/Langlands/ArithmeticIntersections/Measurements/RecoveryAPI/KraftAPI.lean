module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryStatement
public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Recovery of charges (statement)

Paper 1, measurements:S:recovery. Here in the setup of
`RecoveryStatement`, allowing variation of the input arithmetic,
arbitrary clocks, etc.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

/-- Recovery, assuming separation in the input neutral categories. -/
class RecoveryAPI : Prop where
  recover : RecoveryStatement (fun R => ∃ _ : LengthComplete R.N, Separating R.N)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
