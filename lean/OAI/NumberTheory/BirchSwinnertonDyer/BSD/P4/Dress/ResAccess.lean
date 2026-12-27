module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RestrictPlay
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res

/-!
# Accessor: play formula for dressed restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

lemma Dress.res_arrow {C : Context} (X Y : Dress C) :
    X.res Y = (PlayG.res C (.clear _)).arrow X Y := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
