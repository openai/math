module

public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.MapBar

import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.FRep.InductionRestriction

/-!
# Localizing induced representations
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k F L : Type} [Field k] [Field F] [Field L] [NumberField F] [NumberField L]
variable (X : FRep k (AbsGal L)) (f : ClosureHom F L)

theorem loc_galInd (v : FinPlace F) :
    ((X.galInd f).loc v).Iso (pi fun w : v.over f.base =>
      (X.loc w.1).galInd (FinPlace.mapBar f.base ((FinPlace.mem_over ..).mp w.2))) := by
  have hr (w : v.over f.base) :=
    f.exists_isLocRep v.loc w.1.loc
      (FinPlace.mapBar f.base ((FinPlace.mem_over ..).mp w.2)) (fun x =>
        FinPlace.map_algebraMap _ ((FinPlace.mem_over ..).mp w.2) _)
  choose r hr using hr
  exact X.ind_mackey (v.mackey f (fun w : v.over f.base => w.1)
    Subtype.val_injective (fun u hu => ⟨⟨u,(FinPlace.mem_over ..).mpr hu⟩,rfl⟩)
    _ (fun w => (FinPlace.mapBar_isometry _ ((FinPlace.mem_over ..).mp w.2)).continuous) r hr)

theorem loc_galInd_place (v : Place F) :
    ((X.galInd f).galRes v.loc).Iso (pi fun w : v.over f.base =>
      (X.galRes w.1.loc).galInd (Place.mapBar f.base ((Place.mem_over ..).mp w.2))) := by
  have hr (w : v.over f.base) :=
    f.exists_isLocRep v.loc w.1.loc
      (Place.mapBar f.base ((Place.mem_over ..).mp w.2)) (fun x =>
        Place.map_algebraMap _ ((Place.mem_over ..).mp w.2) _)
  choose r hr using hr
  exact X.ind_mackey (v.mackey f (fun w : v.over f.base => w.1)
    Subtype.val_injective (fun u hu => ⟨⟨u,(Place.mem_over ..).mpr hu⟩,rfl⟩)
    _ (fun w => (Place.mapBar_isometry _ ((Place.mem_over ..).mp w.2)).continuous) r hr)

end OAI.NumberTheory.Langlands.FRep
