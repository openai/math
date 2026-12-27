module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Heads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.MeromorphicMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceStable

/-!
# Raw and bundled star systems on the rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

lemma rim_le (p : Site) : B.rim ≤ p.cfg.Ok :=
  fun _ h => ⟨base_valid _, h.2⟩

lemma rim_here (s : B.Rim) : Here B.toContext s.face :=
  (B.stars_valid _).mp s.property.1

lemma rim_iff (s : p.cfg.Plays) : B.rim s ↔ Here B.toContext s.val.face :=
  ⟨fun h => (B.stars_valid _).mp h.1, fun h => ⟨(B.stars_valid _).mpr h, s.property.2⟩⟩

abbrev play (p : Site) (s : B.Rim) : p.cfg.Plays := ⟨s.1,B.rim_le p _ s.2⟩

abbrev plays (p : Site) : B.Rim ⥤ p.cfg.Plays :=
  (show Monotone (B.play p) from fun _ _ h => h).functor


abbrev back := Backdrop.nominal B.toContext
abbrev ash := floorJ (Air.lee J)

@[instance_reducible] def ashRaw : Raw p.cfg C :=
  (B.back.perform y).post (B.ash J)

lemma rawRule : Strong (B.ashRaw J y) (B.back.rate p) :=
  (B.back.stable y (Backdrop.nominal_standard_basin B) (B.ash J)).toStrong

lemma raw : Valid (B.ashRaw J y) := (B.rawRule J y).valid

@[instance_reducible] def rawMap (f : Y ⟶ Z) :
    B.ashRaw J y ⟶ B.ashRaw J z :=
  (B.back.performMap y z f).post (B.ash J)

@[instance_reducible] def rawSeq {U : Primary} (u : p.Admits U)
    {f : Y ⟶ Z} {g : Z ⟶ U} (h : Coeff.Designated f.hom g.hom) :
    RawSeq (B.raw J y) (B.raw J z) (B.raw J u) where
  f := B.rawMap J y z f
  g := B.rawMap J z u g
  exact i := by
    obtain ⟨S⟩ := B.back.perform_splits y z u h i
    exact (S.map (B.ash J)).ses.isSES


abbrev rimG := B.plays p ⋙ (B.raw J y).g
abbrev rimL := B.plays p ⋙ (B.raw J y).l

@[instance_reducible] def rimGL : B.rimG J y ⟶ B.rimL J y :=
  Functor.whiskerLeft _ (B.raw J y).gl

@[instance_reducible] def rimGMap (f : Y ⟶ Z) : B.rimG J y ⟶ B.rimG J z :=
  Functor.whiskerLeft _ ((B.raw J y).ghom (B.raw J z) (B.rawMap J y z f))

@[instance_reducible] def rimLMap (f : Y ⟶ Z) : B.rimL J y ⟶ B.rimL J z :=
  Functor.whiskerLeft _ ((B.raw J y).lhom (B.raw J z) (B.rawMap J y z f))


abbrev tideX (p : Site) := Restrict.waters (Air.lee J) p.S
abbrev tideB (p : Site) := Restrict.mirror (Air.lee J) p.S
abbrev tideN (p : Site) := Restrict.bank (Air.lee J) p.S

abbrev tideI (p : Site) := Restrict.toBetti (Air.lee J) p.S
abbrev tideJ (p : Site) := Restrict.toBank (Air.lee J) p.S


abbrev coast := B.fringe p.guard y.good

abbrev coastCoeff := B.fringeCoeff p.guard y.good z.good

abbrev rimX := B.coast y ⋙ B.tideX J p
abbrev rimB := B.coast y ⋙ B.tideB J p
abbrev rimN := B.coast y ⋙ B.tideN J p

@[instance_reducible] def rimI : B.rimX J y ⟶ B.rimB J y :=
  Functor.whiskerLeft _ (B.tideI J p)

@[instance_reducible] def rimJ : B.rimX J y ⟶ B.rimN J y :=
  Functor.whiskerLeft _ (B.tideJ J p)

@[instance_reducible] def rimXMap (f : Y ⟶ Z) : B.rimX J y ⟶ B.rimX J z :=
  Functor.whiskerRight (B.coastCoeff y z f) (B.tideX J p)

@[instance_reducible] def rimBMap (f : Y ⟶ Z) : B.rimB J y ⟶ B.rimB J z :=
  Functor.whiskerRight (B.coastCoeff y z f) (B.tideB J p)

@[instance_reducible] def rimNMap (f : Y ⟶ Z) : B.rimN J y ⟶ B.rimN J z :=
  Functor.whiskerRight (B.coastCoeff y z f) (B.tideN J p)

/-- Formal X. -/
abbrev foamX : FaceLimit (B.rimX J y ⋙ Pro.const) :=
  B.foam p.guard y.good (B.tideX J p ⋙ Pro.const)

abbrev wrapX :=
  B.wrap p.guard y.good (B.tideX J p ⋙ Pro.const)

/-- Formal B. -/
abbrev foamB : FaceLimit (B.rimB J y ⋙ Pro.const) :=
  B.foam p.guard y.good (B.tideB J p ⋙ Pro.const)

abbrev wrapB :=
  B.wrap p.guard y.good (B.tideB J p ⋙ Pro.const)

/-- Formal N. -/
abbrev foamN : FaceLimit (B.rimN J y ⋙ Pro.const) :=
  B.foam p.guard y.good (B.tideN J p ⋙ Pro.const)

abbrev wrapN :=
  B.wrap p.guard y.good (B.tideN J p ⋙ Pro.const)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
