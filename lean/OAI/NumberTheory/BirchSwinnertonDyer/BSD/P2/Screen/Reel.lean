module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ultra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Crystal

/-! Sharpness on the last wire from the tape. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Screen
open H SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type} {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}
    {A : Arith.{0}} [Shifts A] [Good A]
    {T : Tape A} [T.Good] [T.Detection] {J : T.Jets P}
    (j : J.Valid u a)

public theorem sharp_gap : (tape j).wire.square.IsSharp 1 := by
  exact sharp_final j

end BSD.P2.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
