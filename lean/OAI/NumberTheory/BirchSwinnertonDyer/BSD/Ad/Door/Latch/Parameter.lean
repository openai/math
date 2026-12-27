module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Total

/-!
# Parameter of the punctured line
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

open Plate

abbrev Latch.param (L : Latch) : Param L.R L.U :=
  .of _ L.minus.continuous_atPoint_apply

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
