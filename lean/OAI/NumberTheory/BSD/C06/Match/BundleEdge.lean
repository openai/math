module

public import OAI.NumberTheory.BSD.C06.Match.Edge
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-! Bundle counterparts of the edge links. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle

open ShaFiniteness Stage

variable {A : AC} [A.Tensor]
variable (X Y Z : A.Bundle)

abbrev link12 : Z.tensRight.Link (X ⊗ᵦ Y) ((X ⊗ᵦ Y) ⊗ᵦ Z) :=
  Z.tensRightLink (X ⊗ᵦ Y)

abbrev link23 : X.tensLeft.Link (Y ⊗ᵦ Z) ((X ⊗ᵦ Y) ⊗ᵦ Z) :=
  (X.tensLeftLink (Y ⊗ᵦ Z)).relink (X.assoc Y Z).symm

abbrev link13 : Y.tensLeft.Link (X ⊗ᵦ Z) ((X ⊗ᵦ Y) ⊗ᵦ Z) :=
  (Y.link23 X Z).relink ((Y.braid X).tens (.refl Z))

@[acproj] theorem link12_obj :
    (link12 X Y Z).obj = Obj.link12 X.obj Y.obj Z.obj := rfl

@[acproj] theorem link23_obj :
    (link23 X Y Z).obj = Obj.link23 X.obj Y.obj Z.obj := rfl

@[acproj] theorem link13_obj :
    (link13 X Y Z).obj = Obj.link13 X.obj Y.obj Z.obj := rfl

@[acproj] theorem link12_fiber :
    (link12 X Y Z).fiber = Obj.link12 X.fiber Y.fiber Z.fiber := rfl

@[acproj] theorem link23_fiber :
    (link23 X Y Z).fiber = Obj.link23 X.fiber Y.fiber Z.fiber := rfl

@[acproj] theorem link13_fiber :
    (link13 X Y Z).fiber = Obj.link13 X.fiber Y.fiber Z.fiber := rfl

end OAI.NumberTheory.BSD.AC.Bundle
