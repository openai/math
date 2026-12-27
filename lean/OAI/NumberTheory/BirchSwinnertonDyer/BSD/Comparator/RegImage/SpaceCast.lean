module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space

/-!
# Export Sch as Space

Definitionally commutes with base change. Hom and model conversions
definitionally inverse; model conversions preserve underlying scheme.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSDSpec.RegImage

variable {R : Type} [CommRing R] {X Y : Sch R}

@[instance_reducible]
def space (X : Sch R) : Space R where
  pt := X.pt
  map := X.map

def spaceHom (f : X ⟶ Y) : (space X).Hom (space Y) where
  app := f.app
  naturality := f.naturality

def unspaceHom (f : (space X).Hom (space Y)) : X ⟶ Y where
  app := f.app
  naturality := f.naturality

@[instance_reducible]
def spaceModel (m : X.Model) : (space X).Model where
  obj := m.obj
  equiv := m.equiv
  naturality i h x := congrArg (·.left) (m.naturality i h x)

@[instance_reducible]
def unspaceModel {S : Space R} (m : S.Model) :
    SchemeModel (@S.pt) (@S.map) where
  obj := m.obj
  equiv := m.equiv
  naturality i h x := Over.OverMorphism.ext (m.naturality i h x)

@[instance_reducible]
def unspace {S : Space R} (m : S.Model) : Sch R where
  pt := S.pt
  map := S.map
  representable := ⟨unspaceModel m⟩

/-- Export the coordinates on projective space. -/
@[instance_reducible]
def ps (R ι : Type) [CommRing R] : (space (PS R ι)).PS ι where
  equiv {S} _ _ := {
    toFun := fun (x : PS.Point ι S) => ⟨x.ker,x.inv⟩
    invFun := fun x => ⟨x.ker,x.inv⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  nat i _ x := PS.Point.maps_map x i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
