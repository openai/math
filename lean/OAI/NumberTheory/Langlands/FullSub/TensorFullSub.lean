module

public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# Full subcategories closed under tensor

The semimonoidal structure restricts, as does the monoidal structure if also
closed under tensor unit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FullSub

open CategoryTheory.Langlands

open scoped Ac

variable {C D : Ac} (P : FullSub C)

section

variable [SemTensor C]

class MulClosed : Prop where
  mul : ∀ {X Y}, P.mem X → P.mem Y → P.mem (X ⊗ₒ Y)

variable [P.MulClosed]

instance : SemTensor P.cat where
  tObj X Y := ⟨_, MulClosed.mul X.2 Y.2⟩
  tMap f g := P.incl.map f ⊗ₐ P.incl.map g
  tMap_aid X Y := tMap_aid X.1 Y.1
  tMap_seq f f' g g' :=
    tMap_seq (P.incl.map f) (P.incl.map f') (P.incl.map g) (P.incl.map g')
  add_tMap f f' g := add_tMap (P.incl.map f) (P.incl.map f') (P.incl.map g)
  tMap_add f g g' := tMap_add (P.incl.map f) (P.incl.map g) (P.incl.map g')
  tAssoc X Y Z := P.liftIso (tAssoc X.1 Y.1 Z.1)
  tAssoc_nat f g h := tAssoc_nat (P.incl.map f) (P.incl.map g) (P.incl.map h)
  tPentagon W X Y Z := tPentagon W.1 X.1 Y.1 Z.1
  tBraid X Y := P.liftIso (tBraid X.1 Y.1)
  tBraid_nat f g := tBraid_nat (P.incl.map f) (P.incl.map g)
  tSymmetry X Y := tSymmetry X.1 Y.1
  tHexagon X Y Z := tHexagon X.1 Y.1 Z.1

@[instance_reducible] def inclST : STFun P.cat C where
  toAF := P.incl
  mul _ _ := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl

def liftST [SemTensor D] (F : STFun D C) (h : ∀ X, P.mem (F X)) :
    STFun D P.cat where
  toAF := P.lift F h
  mul X Y := P.liftIso (F.mul X Y)
  mul_nat f g := F.mul_nat f g
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y

end

variable [Tensor C]

class UnitClosed : Prop where
  unit : P.mem (tUnit C)

variable [P.MulClosed] [P.UnitClosed]

instance : Tensor P.cat where
  tUnit := ⟨_, UnitClosed.unit⟩
  tLUnit X := P.liftIso (tLUnit X.1)
  tRUnit X := P.liftIso (tRUnit X.1)
  tLUnit_nat f := tLUnit_nat (P.incl.map f)
  tRUnit_nat f := tRUnit_nat (P.incl.map f)
  tTriangle X Y := tTriangle X.1 Y.1

@[instance_reducible] def inclT : TFun P.cat C where
  toSTFun := P.inclST
  unit := IsoA.refl _
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

def liftT [Tensor D] (F : TFun D C) (h : ∀ X, P.mem (F X)) :
    TFun D P.cat where
  toSTFun := P.liftST F h
  unit := P.liftIso F.unit
  lunit X := F.lunit X
  runit X := F.runit X

end OAI.NumberTheory.Langlands.FullSub
