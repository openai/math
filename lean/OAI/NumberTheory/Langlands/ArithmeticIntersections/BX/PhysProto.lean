module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Basis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Loom

/-! # Proto-physical payload before selection -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection

structure PhysProto (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (u : Basis) where
  swatch : Swatch B u.single.loom ((Meters.Physical.script T).multi u.atlas)

namespace PhysProto
variable {B : Base} {T : PlaceTower} {u : Basis}

def marking [HaveSys] [LengthComplete B.R.G] (P : PhysProto B T u) : Marking B :=
  P.swatch.mark (Meters.Physical.stencil.multi u.atlas)

variable [HaveSun] [Full B.R]

/-- `Level` can also be recovered on a selecting base,
so not assumed here. -/
structure Ready (P : PhysProto B T u) (E : Set Nat.Primes) : Prop where
  swatch : P.swatch.Valid E
  tight : P.swatch.Tight E

structure Valid (P : PhysProto B T u) : Prop extends P.Ready Set.univ where
  level : P.swatch.Level

end PhysProto
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
