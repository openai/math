module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.MapBar

import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.FRep.LocRes

/-! Global WD restriction compatibility -/

public section
namespace OAI.NumberTheory.Langlands.FRep

open LocalWeil FinPlace

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} (f : ClosureHom F L)
  {v : FinPlace F} {w : FinPlace L}

theorem wd_galRes (h : (X.loc v).LocalGeometric) (hw : w.restrict f.base = v) :
    ((X.galRes f).wd w).Iso
      ((X.wd v).comp _ (compatible_map _ (mapBar_isometry _ hw).continuous)) := by
  have e := X.loc_galRes f hw
  have hi := mapBar_isometry _ hw
  have h' := h.galRes _ hi
  exact ((e.localGeometric_iff.mpr h').localWD_iso h' e).trans (h.localWD_galRes _ hi)

theorem Geometric.wd_galRes (h : X.Geometric) (hw : w.restrict f.base = v) :
    ((X.galRes f).wd w).Iso
      ((X.wd v).comp _ (compatible_map _ (mapBar_isometry _ hw).continuous)) :=
  FRep.wd_galRes f (h.loc v) hw

end OAI.NumberTheory.Langlands.FRep
