module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.ActorZip

/-! # Zip description of crossing -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor

public theorem cross_eq {g : GalAbs ℚ} {k : ℂˣ} (a : Actor g k) {R : Type} [CommRing R]
    {r s : R →+* Qbar} (h : (placeAlg g).comp r = s) (D : Dia (QP R)) :
    a.cross h D = (a.zip h).move D () := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
