module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx

/-! Private-import accessor. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

public theorem allowed_iff {P : Type} (d : P → P → ℝ) :
    Allowed d ↔ ∃ F : TF P ℚ, F.Modular ∧ F.dist = d := by rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
