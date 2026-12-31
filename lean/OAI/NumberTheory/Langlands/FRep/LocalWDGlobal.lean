module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.FRep.GeoLoc

/-!
# WD of a global representation at a finite place
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))

/-- WD of global representation (at given place). Use on geometric inputs. -/
abbrev wd (v : FinPlace F) : WD (QpBar p) (LocalWeil v.Comp) :=
  (X.loc v).localWD

/-- Map on WD induced by an intertwiner. -/
abbrev wdMap {Y : FRep (QpBar p) (AbsGal F)} (v : FinPlace F) (f : X.Hom Y) :
    (X.wd v).Hom (Y.wd v) :=
  (X.loc v).localWDMap ⟨f.toLinearMap, fun g => f.isIntertwining' (v.loc.galMap g)⟩

end OAI.NumberTheory.Langlands.FRep

