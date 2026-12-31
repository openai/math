module

public import OAI.NumberTheory.Langlands.Ac.Quiver.AbelBasic
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ac.Quiver

open CategoryTheory.Langlands

variable (Q : Ac.Quiver) {C D : Ac}

section Sem
variable [SemTensor C]

@[instance_reducible]
def tensorObj (X Y : Q.cat C) : Q.cat C :=
  Q.obj (fun i => Q.eval i X ⊗ₒ Q.eval i Y) (fun e => Q.arrow e X ⊗ₐ Q.arrow e Y)

variable {X Y X' Y' : Q.cat C}

def tensorMap (f : Mor X X') (g : Mor Y Y') :
    Mor (Q.tensorObj X Y) (Q.tensorObj X' Y') :=
  Q.hom (fun i => (Q.eval i).map f ⊗ₐ (Q.eval i).map g) fun e => by
    simp only [tensorObj, arrow_obj, tMap_seq_tMap, Q.natural]

instance : SemTensor (Q.cat C) where
  tObj := Q.tensorObj
  tMap := Q.tensorMap
  tMap_aid X Y := Q.ext fun i => tMap_aid (Q.eval i X) (Q.eval i Y)
  tMap_seq f f' g g' := Q.ext fun i =>
    tMap_seq ((Q.eval i).map f) ((Q.eval i).map f') ((Q.eval i).map g) ((Q.eval i).map g')
  add_tMap f f' g := Q.ext fun i => add_tMap ((Q.eval i).map f)
    ((Q.eval i).map f') ((Q.eval i).map g)
  tMap_add f g g' := Q.ext fun i => tMap_add ((Q.eval i).map f)
    ((Q.eval i).map g) ((Q.eval i).map g')
  tAssoc X Y Z := Q.iso (fun i => tAssoc (Q.eval i X) (Q.eval i Y) (Q.eval i Z))
    fun e => (tAssoc_nat (Q.arrow e X) (Q.arrow e Y) (Q.arrow e Z)).symm
  tAssoc_nat f g h := Q.ext fun i => tAssoc_nat ((Q.eval i).map f)
    ((Q.eval i).map g) ((Q.eval i).map h)
  tPentagon W X Y Z := Q.ext fun i => tPentagon (Q.eval i W) (Q.eval i X) (Q.eval i Y) (Q.eval i Z)
  tBraid X Y := Q.iso (fun i => tBraid (Q.eval i X) (Q.eval i Y))
    fun e => (tBraid_nat (Q.arrow e X) (Q.arrow e Y)).symm
  tBraid_nat f g := Q.ext fun i => tBraid_nat ((Q.eval i).map f) ((Q.eval i).map g)
  tSymmetry X Y := Q.ext fun i => tSymmetry (Q.eval i X) (Q.eval i Y)
  tHexagon X Y Z := Q.ext fun i => tHexagon (Q.eval i X) (Q.eval i Y) (Q.eval i Z)

@[simp] theorem eval_tensor (X Y : Q.cat C) (i) :
    Q.eval i (X ⊗ₒ Y) = Q.eval i X ⊗ₒ Q.eval i Y := rfl

@[simp] theorem arrow_tensor (X Y : Q.cat C) (e) :
    Q.arrow e (X ⊗ₒ Y) = Q.arrow e X ⊗ₐ Q.arrow e Y := rfl

@[simp] theorem eval_map_tensor (f : Mor X X') (g : Mor Y Y') (i) :
    (Q.eval i).map (f ⊗ₐ g) = (Q.eval i).map f ⊗ₐ (Q.eval i).map g := rfl


@[simp] theorem eval_map_tAssoc_hom (X Y Z : Q.cat C) (i) :
    (Q.eval i).map (tAssoc X Y Z).hom =
      (tAssoc (Q.eval i X) (Q.eval i Y) (Q.eval i Z)).hom := rfl

@[simp] theorem eval_map_tAssoc_inv (X Y Z : Q.cat C) (i) :
    (Q.eval i).map (tAssoc X Y Z).inv =
      (tAssoc (Q.eval i X) (Q.eval i Y) (Q.eval i Z)).inv := rfl

@[simp] theorem eval_map_tBraid_hom (X Y : Q.cat C) (i) :
    (Q.eval i).map (tBraid X Y).hom =
      (tBraid (Q.eval i X) (Q.eval i Y)).hom := rfl

@[simp] theorem eval_map_tBraid_inv (X Y : Q.cat C) (i) :
    (Q.eval i).map (tBraid X Y).inv =
      (tBraid (Q.eval i X) (Q.eval i Y)).inv := rfl

end Sem

variable [Tensor C] [Tensor D]

instance : Tensor (Q.cat C) where
  tUnit := Q.const C (tUnit C)
  tLUnit X := Q.iso (fun i => tLUnit (Q.eval i X)) fun e => (tLUnit_nat (Q.arrow e X)).symm
  tRUnit X := Q.iso (fun i => tRUnit (Q.eval i X)) fun e => (tRUnit_nat (Q.arrow e X)).symm
  tLUnit_nat f := Q.ext fun i => tLUnit_nat ((Q.eval i).map f)
  tRUnit_nat f := Q.ext fun i => tRUnit_nat ((Q.eval i).map f)
  tTriangle X Y := Q.ext fun i => tTriangle (Q.eval i X) (Q.eval i Y)

@[simp] theorem eval_unit (i) : Q.eval i (tUnit (Q.cat C)) = tUnit C := rfl
@[simp] theorem arrow_unit (e) : Q.arrow e (tUnit (Q.cat C)) = aid (tUnit C) := rfl

@[simp] theorem eval_map_tLUnit_hom (X : Q.cat C) (i) :
    (Q.eval i).map (tLUnit X).hom =
      (tLUnit (Q.eval i X)).hom := rfl

@[simp] theorem eval_map_tLUnit_inv (X : Q.cat C) (i) :
    (Q.eval i).map (tLUnit X).inv =
      (tLUnit (Q.eval i X)).inv := rfl

@[simp] theorem eval_map_tRUnit_hom (X : Q.cat C) (i) :
    (Q.eval i).map (tRUnit X).hom =
      (tRUnit (Q.eval i X)).hom := rfl

@[simp] theorem eval_map_tRUnit_inv (X : Q.cat C) (i) :
    (Q.eval i).map (tRUnit X).inv =
      (tRUnit (Q.eval i X)).inv := rfl

@[instance_reducible]
def evalT (i : Q.Vertex) : TFun (Q.cat C) C where
  toAF := Q.eval i
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

@[instance_reducible]
def constT (C : Ac) [Tensor C] : TFun C (Q.cat C) where
  toAF := Q.const C
  mul X Y := Q.iso (fun _ => IsoA.refl (X ⊗ₒ Y)) fun _ => by simp [IsoA.refl]
  unit := IsoA.refl _
  mul_nat _ _ := Q.ext fun i => by simp [IsoA.refl]
  assoc _ _ _ := Q.ext fun i => by simp [IsoA.refl]
  braid _ _ := Q.ext fun i => by simp [IsoA.refl]
  lunit _ := Q.ext fun i => by simp [IsoA.refl]
  runit _ := Q.ext fun i => by simp [IsoA.refl]

@[instance_reducible]
def mapT (F : TFun C D) : TFun (Q.cat C) (Q.cat D) where
  toAF := Q.map F.toAF
  mul X Y := Q.iso (fun i => F.mul (Q.eval i X) (Q.eval i Y))
    fun e => (F.mul_nat (Q.arrow e X) (Q.arrow e Y)).symm
  unit := Q.iso (fun _ => F.unit) fun _ => by simp
  mul_nat f g := Q.ext fun i => F.mul_nat ((Q.eval i).map f) ((Q.eval i).map g)
  assoc X Y Z := Q.ext fun i => F.assoc (Q.eval i X) (Q.eval i Y) (Q.eval i Z)
  braid X Y := Q.ext fun i => F.braid (Q.eval i X) (Q.eval i Y)
  lunit X := Q.ext fun i => F.lunit (Q.eval i X)
  runit X := Q.ext fun i => F.runit (Q.eval i X)

end OAI.NumberTheory.Langlands.Ac.Quiver
