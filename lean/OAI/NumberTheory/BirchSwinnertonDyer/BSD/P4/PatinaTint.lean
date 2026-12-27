module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Prism.Diffraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Azimuth

/-! # Transport for activated prism -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight


namespace BSD.P4.Basin
open Rec Rect Rect.Backdrop

variable (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

@[instance_reducible] def kiteCoeff (I) : B.kite Y I ⟶ B.kite Z I where
  app i := B.canopy.send f (.cell (B.sail I i))
  naturality i j a := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [kite_map _ _ _ n, kite_map _ _ _ n]
    exact (B.canopy.send_go f (.act (B.sail_grow I n a.le)) (.act (B.sail_grow I n a.le))).symm

@[instance_reducible] def gliderCoeff (I) : B.glider Y I ⟶ B.glider Z I where
  app i := B.canopy.seatSend f (B.pool.mapJ f) (B.bench I i)
  naturality _ _ a := truss_up_send f (B.bench_le I a.le) (B.bench_berthed ..).aloft

@[instance_reducible] def prismCoeff {I} (h : I ≤ iris) :
    Prism.Map (B.prism Y h) (B.prism Z h) where
  tint := B.kiteCoeff f I
  mast := (payQ _).map (B.pool.mapJ f)
  aug := B.gliderCoeff f I
  drop i := truss_up_send f (B.bench_sail I i) (B.sail_berthed ..).aloft
  head := (id_comp _).trans (comp_id _).symm
  rm a := truss_undo_send f (B.bench_drop h a) ((B.bench_berthed ..).span _)

end BSD.P4.Basin

namespace BSD.P4.Rec.Yardarm
open Rect Shore P3.Paired SharedCat
variable {C : Type*} [Category.{1} C] [Abelian C] (a : Yardarm C)

attribute [local instance_reducible] IP.const PIP.const Pro.const Tunnel.id

abbrev shade : a.E.raw.A ⟶ a.F.raw.A := a.between.AMap

abbrev glass := Functor.whiskerLeft a.B.along a.shade

abbrev tint (I) : a.E.foil I ⟶ a.F.foil I :=
  Functor.whiskerRight (a.B.kiteCoeff a.f I) a.E.vqa

lemma edge (I i) :
    (a.E.edge I i).hom ≫ (a.tint I).app i =
      a.between.herePIP (markPlate (a.E.sail I i)) ≫ (a.F.edge I i).hom := by
  rw [Valid.hom_herePIP]
  exact (a.E.angle.hom.naturality ((a.B.kiteCoeff a.f I).app i)).symm

variable {I : Slab}

lemma glow (h : Venue.Tall I) (i) :
    a.E.glow h i ≫ (a.tint I).app i =
      a.between.AMap.app (a.B.along.obj i) ≫ a.F.glow h i := by
  rw [Venue.glow,assoc,edge,Venue.glow,a.between.AMap_cell_assoc]
  rfl

lemma gloss (h : Venue.Tall I) :
    a.E.gloss h ≫ a.tint I = a.glass ≫ a.F.gloss h :=
  NatTrans.ext (funext (a.glow h))

abbrev film (I) := box.cochainFunctor.map (a.tint I)

lemma RA :
    a.E.RA ≫ box.cochainFunctor.map a.glass =
      a.bundle.R ≫ a.F.RA := by
  have e : a.E.raw.RA ≫ a.shade =
      a.E.raw.Rhom a.F.raw a.raw ≫ a.F.raw.RA :=
    NatTrans.ext (funext fun i => (a.between.RMap_RA i).symm)
  have z := congrArg a.B.reel.map e
  rw [Functor.map_comp,Functor.map_comp] at z
  exact z

lemma hang (h : Venue.Tall I) :
    a.E.hang h ≫ a.film I =
      a.bundle.R ≫ a.F.hang h := by
  have g : a.E.spread h ≫ a.film I =
      box.cochainFunctor.map a.glass ≫ a.F.spread h := by
    have e := congrArg box.cochainFunctor.map (a.gloss h)
    rw [Functor.map_comp,Functor.map_comp] at e
    exact e
  rw [Venue.hang,assoc,g]
  exact (assoc ..).symm.trans ((a.RA =≫ a.F.spread h).trans (assoc ..))

abbrev prism (h : I ≤ iris) :
    Prism.Map (a.E.prism h) (a.F.prism h) :=
  (a.B.prismCoeff a.f h).push a.E.vqa

@[instance_reducible] def link : a.E.repair.Linkage a.F.repair where
  base := a.transport
  sea := a.bundle.R
  film := (a.film lakeBed).f
  cap := a.cap
  ray := a.ray
  low i := congrArg (fun z => z.f i) (a.hang Venue.lake_tall)
  v i := (a.prism lake_iris).v (cap := a.cap) (e:=a.E.rig.root) (e':=a.F.rig.root) a.root i
  j i := (a.prism lake_iris).j (cap := a.cap) (e:=a.E.rig.root) (e':=a.F.rig.root) a.root i
  h i := (a.prism lake_iris).h (i+1) i

@[instance_reducible] def stages : a.link.Stages a.E.knife a.F.knife where
  cell := a.cell
  fromCap s i := a.slide r₀.ν s i
  toCap s i := a.slide s r₀.ν i
  view := a.view

end BSD.P4.Rec.Yardarm

end OAI.NumberTheory.BirchSwinnertonDyer
