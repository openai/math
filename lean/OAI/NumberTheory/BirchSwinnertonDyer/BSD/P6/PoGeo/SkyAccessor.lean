module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyData.SkyLaws
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky

/-!
# Accessor for Sky validity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

theorem SkyData.valid_iff (D : SkyData F t a) : D.Valid ↔ D.Laws := by
  rfl

theorem Sky.laws (S : Sky F t a) : S.toSkyData.Laws :=
  S.toSkyData.valid_iff.mp S.valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
