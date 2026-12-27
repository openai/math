module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry

/-!
# Eligible realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped _root_.Topology

namespace Rzn

/--
A geometric generator: some degree of the cohomology of a smooth quasi-projective
variety over Qbar. (Opaque to lighten imports.)
-/
@[no_expose] def Obj.Geometric (A : Obj) : Prop := by
  exact A.IsGenerator

/-- The class generated from geometric generators, by taking tensors, products,
twists and subquotients. -/
inductive Eligible : {V : Type} → [AddCommGroup V] → [Module ℚ V] → Rzn V → Prop
  | of_geometric {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
      (hx : X.pack.Geometric) : Eligible X
  | piece {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
      {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}
      (hx : Eligible X) (h : Y.Piece X) : Eligible Y
  | prod {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
      {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}
      (hx : Eligible X) (hy : Eligible Y) : Eligible (X.prod Y)
  | tensor {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
      {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}
      (hx : Eligible X) (hy : Eligible Y) : Eligible (X.tensor Y)
  | twist {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
      (hx : Eligible X) (m : ℤ) : Eligible (X.twist m)

/-- Our period orbit target, for the AlgBoost endgame. -/
def PeriodOrbit : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V),
    X.Eligible → X.OrbitRule ∧ X.LineRule

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
