module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec.Implementation

/-!
# The Euler comparison in the joint machine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec

open BSDSpec Ports P4 P4.Spec

/-- The specified determinant potentials compare with the Euler products.
All machines arising as here. -/
theorem comparison (B : Basin) : Comparison (machine B) pantry compass := by
  exact comparison_impl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec
