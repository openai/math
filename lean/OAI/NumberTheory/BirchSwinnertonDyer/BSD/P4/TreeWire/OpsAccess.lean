module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laws
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide

/-!
# Accessor: operations of a tree wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

lemma TreeWire.ops_eq {C : Context} (X : TreeWire C) :
    X.fill.ops = X.playOps := by
  rw [show X.fill = X.sealed by rfl, TreeWire.sealed_ops]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
