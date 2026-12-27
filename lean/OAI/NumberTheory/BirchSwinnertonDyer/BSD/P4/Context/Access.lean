module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.HelmImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Helm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Helm

/-! # Accessor to actual provider -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound
theorem Context.helm_eq (C : Context) : C.helm = C.realHelm := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
