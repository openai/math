module

public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.MapBar
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Localization commutes with restriction
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k F L : Type} [Field k] [Field F] [Field L] [NumberField F] [NumberField L]
variable (X : FRep k (AbsGal F)) (f : ClosureHom F L)

theorem loc_galRes {v : FinPlace F} {w : FinPlace L}
    (hw : w.restrict f.base = v) :
    ((X.galRes f).loc w).Iso ((X.loc v).galRes (FinPlace.mapBar f.base hw)) :=
  X.galRes_iso_of_square f v.loc w.loc _ <| RingHom.ext fun x =>
    (FinPlace.map_algebraMap f.base hw x).symm

theorem loc_galRes_place {v : Place F} {w : Place L}
    (hw : w.restrict f.base = v) :
    ((X.galRes f).galRes w.loc).Iso ((X.galRes v.loc).galRes (Place.mapBar f.base hw)) :=
  X.galRes_iso_of_square f v.loc w.loc _ <| RingHom.ext fun x =>
    (Place.map_algebraMap f.base hw x).symm

end OAI.NumberTheory.Langlands.FRep
