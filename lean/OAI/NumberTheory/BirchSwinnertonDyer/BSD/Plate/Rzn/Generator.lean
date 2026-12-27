module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible

/-!
# Explicit geometric generators for eligibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped _root_.Topology

namespace Rzn


theorem Obj.geometric_iff (A : Obj) : A.Geometric ↔ A.IsGenerator := by
  rfl

theorem Obj.Geometric.exists {A : Obj} (h : A.Geometric) :
    ∃ (X : QP Qbar) (i : ℤ), A = (X.realizeN (.id _) i).pack :=
  A.geometric_iff.mp h

theorem geometric_generator (X : QP Qbar) (i : ℤ) :
    (X.realizeN (.id _) i).pack.Geometric :=
  (Obj.geometric_iff _).mpr ⟨X,i,rfl⟩

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
