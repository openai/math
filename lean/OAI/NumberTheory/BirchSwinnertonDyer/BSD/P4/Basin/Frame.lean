module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake

/-! # Simultaneous residue comparison for coefficient systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Basin

open SharedCat Rect Shore Rec

variable (B : Basin) {S : Set Nat.Primes}
variable {C : Type*} [Category.{1} C] [Abelian C]

section
variable (J : Fog B.R ⥤ C) [J.Additive] {Y Z : Primary}
  (x : Guarded S) (y : Entry S Y) (z : Entry S Z)

abbrev pipeCoeff (f : Y ⟶ Z) : pipe J (B.enter x y) ⟶ pipe J (B.enter x z) :=
  B.enterMap x y z (spring J S) f _ _

@[reassoc] lemma qPipe_coeff (f : Y ⟶ Z) :
    B.qPipe J x y ≫ B.pipeCoeff J x y z f =
      B.reel.map (B.foamCoeff x y z (spring J S) f) ≫ B.qPipe J x z :=
  B.project_coeff ..

end

variable (J : Air B.R ⥤ C) [J.Additive] {p : Site}

abbrev mistCoeff {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) :=
  B.pipeCoeff (Air.lee J) p.guard y.good z.good f

@[reassoc] lemma qPipe_mist {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) :
    B.qPipe _ _ _ ≫ B.mistCoeff J y z f =
      (B.bundleMap J y z f).X ≫ B.qPipe _ _ _ :=
  B.qPipe_coeff ..

variable (p)

/-- Compressed residue comparison in all coefficients, natural on aligned pairs. -/
structure Patina (g : ∀ Y, B.Song Y) where
  screen {Y : Primary} (y : p.Admits Y) :
    Screen (Air.lee J) (B.enter p.guard y.good) (g Y).motif
      (B.qPipe (Air.lee J) p.guard y.good) (B.bundle J y).k
  map {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) : (screen y).Z ⟶ (screen z).Z
  u_map {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) (s i) :
    (screen y).u s i ≫ (map y z f).f i =
      (glaze (Air.lee J)).map (B.bearingDia f s i) ≫ (screen z).u s i
  push_map {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) :
    (screen y).push ≫ map y z f = (B.bundleMap J y z f).R ≫ (screen z).push
  k_map {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) (h : B.Aligned Y Z) :
    (screen y).k ≫ map y z f = B.mistCoeff J y z f ≫ (screen z).k
  square_map {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) (h : B.Aligned Y Z) (i j) :
    (screen y).square.hom i j ≫ (map y z f).f j =
      (B.bundleMap J y z f).X.f i ≫ (screen z).square.hom i j

attribute [reassoc] Patina.u_map Patina.push_map Patina.k_map Patina.square_map

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
