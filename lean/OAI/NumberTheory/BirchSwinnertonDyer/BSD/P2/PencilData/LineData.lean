module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs

/-! Raw pencil data on the projective line. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries

namespace BSD.P2.PencilData

local notation "𝕂" => AlgebraicClosure ℚ

@[instance_reducible]
def projectiveLine : PencilData where
  Gen := Unit
  unit := ()
  start _ := 0
  table _ _ := Finsupp.single ⟨(),0,0⟩ 1
  Point := Option 𝕂
  tGen _ _ := 1
  tX
    | some a => PowerSeries.C a + PowerSeries.X
    | none => 1
  tY
    | some _ => 1
    | none => PowerSeries.X

end BSD.P2.PencilData

end OAI.NumberTheory.BirchSwinnertonDyer
