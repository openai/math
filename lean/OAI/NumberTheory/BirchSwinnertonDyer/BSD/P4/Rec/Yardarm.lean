module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.World.Globe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue.Visor

/-! # Two venues and the coefficient map in between -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec
open Rect Shore

/-- Shall compare the residue calculations at this common evaluation. -/
structure Yardarm (C : Type*) [Category.{1} C] [Abelian C] where
  B : Basin
  Y : Primary
  Z : Primary
  f : Y ⟶ Z
  p : Site
  y : p.Admits Y
  z : p.Admits Z
  J : Air B.R ⥤ C
  add : J.Additive

attribute [instance] Yardarm.add

end BSD.P4.Rec

namespace BSD.P4.Rec.Yardarm
open Rect Shore P3.Paired SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C] (a : Yardarm C)

abbrev E : Venue C := ⟨a.B,a.Y,a.p,a.y,a.J,a.add⟩
abbrev F : Venue C := ⟨a.B,a.Z,a.p,a.z,a.J,a.add⟩

@[instance_reducible] def world : World.Map a.E.blue a.F.blue where
  sys := (a.B.rropeCoeff _ _ _ a.f).map a.E.spring
  pair := Pair.mapHom a.E.spring (a.B.enterCoeff _ _ _ a.f)
  inter := (a.B.rlines_inter _ _ _ a.f).whisker a.E.spring

abbrev bundle := a.B.bundleMap a.J a.y a.z a.f

lemma cube : a.world.cube = a.bundle.X := a.B.wrap_coeff_reel ..

end BSD.P4.Rec.Yardarm

end OAI.NumberTheory.BirchSwinnertonDyer
