module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.GeometricProof

/-!
# Facts on geometric generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped _root_.Topology

namespace Rzn

theorem unit_eligible : unit.Eligible := by
  exact unit_eligible'

theorem Obj.Geometric.rationalF {A : Obj} (h : A.Geometric) : A.X.RationalF := by
  exact h.rationalF'

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
