module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HelmSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.HelmImpl

/-! # The arithmetic sector provider -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound

/-- The provider. -/
noncomputable def Context.helm (C : Context) : Helm C := by
  exact C.realHelm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
