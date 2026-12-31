module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.IndAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.MapBar

import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.FRep.InductionLoc
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Global WD induction compatibility -/

namespace OAI.NumberTheory.Langlands.FRep

open LocalWeil FinPlace

private theorem iso_pi {k W ι : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] [Finite ι] {X Y : ι → WD k W} (h : ∀ i, (X i).Iso (Y i)) :
    (WD.pi X).Iso (WD.pi Y) :=
  let e i := Classical.choice (h i)
  ⟨⟨Equiv.piCongr (fun i => (e i).r), fun x => funext (fun i => (e i).map_N' (x i))⟩⟩

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  {p : ℕ} [Fact p.Prime]
  [LocalWDData]

/-- WD induced from the place over `v`. -/
public noncomputable abbrev indWd (X : FRep (QpBar p) (AbsGal L))
    (f : ClosureHom F L) (v : FinPlace F) (w : v.over f.base) :
    WD (QpBar p) (LocalWeil v.Comp) :=
  let hc := (mapBar_isometry _ ((mem_over ..).mp w.2)).continuous
  (X.wd w.1).ind _ (compatible_map _ hc) (isOpenEmbedding_map _ hc).isOpenMap

variable [PeriodRings] [GeoAPI] [IndGeomAPI] [LocalWDTheory] [LocalWDIndAPI]
  {X : FRep (QpBar p) (AbsGal L)} (f : ClosureHom F L) (v : FinPlace F)

public theorem wd_galInd (h : ∀ w : v.over f.base, (X.loc w.1).LocalGeometric) :
    ((X.galInd f).wd v).Iso (WD.pi (X.indWd f v)) := by
  have hi (w : v.over f.base) := mapBar_isometry _ ((mem_over ..).mp w.2)
  have h' (w : v.over f.base) := (h w).galInd _ (hi w)
  have hp := localGeometric_pi_iff.mpr h'
  have e := X.loc_galInd f v
  exact ((e.localGeometric_iff.mpr hp).localWD_iso hp e).trans <|
    (localWD_pi h').trans <| iso_pi (fun w => (h w).localWD_galInd _ (hi w))

public theorem Geometric.wd_galInd (h : X.Geometric) :
    ((X.galInd f).wd v).Iso (WD.pi (X.indWd f v)) :=
  FRep.wd_galInd f v fun _ => h.loc _

end OAI.NumberTheory.Langlands.FRep
