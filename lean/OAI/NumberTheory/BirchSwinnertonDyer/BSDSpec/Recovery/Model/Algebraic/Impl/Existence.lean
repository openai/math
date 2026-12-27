module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Interface
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Construct

/-!
# Existence of a certificate machine
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl

theorem nonempty_machine : Nonempty Machine := by
  exact construct_machine

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
