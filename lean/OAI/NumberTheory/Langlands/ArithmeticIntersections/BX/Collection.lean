module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.PhysProto

/-! # Collection of both systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

structure Collection (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (u : Basis) where
  ordinary (o : Frame u) : Ordinary B T C o.val
  proto : PhysProto B T u

namespace Collection
variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {u : Basis}

def ordMarking [HaveSys] [LengthComplete B.R.G] (D : Collection B T C u) : Marking B :=
  ⨆ o, (D.ordinary o).marking

structure Valid [HaveSun] [Full B.R] (D : Collection B T C u) (a : Marking B) : Prop where
  ordinary (o) : (D.ordinary o).Correct
  proto : D.proto.Valid
  joint : Marking.Joint (a ⊔ D.proto.marking ⊔ D.ordMarking)

end Collection
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
