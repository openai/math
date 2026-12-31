module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# Categories on bundles

`R.B`: integral arrows between bundles
`R.GB`: generic arrows between bundles

Both use the same type of objects and same tensor/biproduct operations on objects.
These are implicit reducible; Ac.Obj, Mor semireducible (`change` for crossing between wrappers).

* `R.obj`, `R.gen`: underlying object, generic object as additive functors on B
* `R.objT`, `R.genT`: strictly preserve tensor
* `R.weaken` from B to GB; `R.gb` from GB to G

We spell out the two definitions in parallel for definitional equality of the structure
maps (particularly on objects).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith}

/-- Bundles and integral arrows. -/
@[instance_reducible]
def B (R : Arith) : Ac where
  Carrier := R.Bundle
  Hom X Y := Mor X.obj Y.obj
  id X := aid X.obj
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := 0
  id_zero := Mor.aid_zero _
  plus := Bundle.bip
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  inl_fst _ _ := bip.inl_fst ..
  inl_snd _ _ := bip.inl_snd ..
  inr_fst _ _ := bip.inr_fst ..
  inr_snd _ _ := bip.inr_snd ..
  total _ _ := bip.total ..

@[instance_reducible]
def Bundle.inB (A : R.Bundle) : R.B := A

@[instance_reducible]
def obj (R : Arith) : AF R.B R.C where
  obj := Bundle.obj
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def isoObj {X Y : R.B} (e : IsoA (R.obj X) (R.obj Y)) : IsoA X Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

instance : Tensor R.B where
  tObj := Bundle.tensor
  tMap f g := R.obj.map f ⊗ₐ R.obj.map g
  tMap_aid X Y := SemTensor.tMap_aid (R.obj X) (R.obj Y)
  tMap_seq f f' g g' := SemTensor.tMap_seq (R.obj.map f) (R.obj.map f') (R.obj.map g) (R.obj.map g')
  add_tMap f f' g := SemTensor.add_tMap (R.obj.map f) (R.obj.map f') (R.obj.map g)
  tMap_add f g g' := SemTensor.tMap_add (R.obj.map f) (R.obj.map g) (R.obj.map g')
  tAssoc X Y Z := isoObj (tAssoc (R.obj X) (R.obj Y) (R.obj Z))
  tBraid X Y := isoObj (tBraid (R.obj X) (R.obj Y))
  tUnit := R.unit
  tLUnit X := isoObj (tLUnit (R.obj X))
  tRUnit X := isoObj (tRUnit (R.obj X))
  tAssoc_nat f g h := tAssoc_nat (R.obj.map f) (R.obj.map g) (R.obj.map h)
  tBraid_nat f g := tBraid_nat (R.obj.map f) (R.obj.map g)
  tPentagon W X Y Z := tPentagon (R.obj W) (R.obj X) (R.obj Y) (R.obj Z)
  tSymmetry X Y := tSymmetry (R.obj X) (R.obj Y)
  tHexagon X Y Z := tHexagon (R.obj X) (R.obj Y) (R.obj Z)
  tLUnit_nat f := tLUnit_nat (R.obj.map f)
  tRUnit_nat f := tRUnit_nat (R.obj.map f)
  tTriangle X Y := tTriangle (R.obj X) (R.obj Y)

instance : QLinear R.B where
  isIso_nsmul_aid X n hn := by
    obtain ⟨g, h, h'⟩ := QLinear.isIso_nsmul_aid (R.obj X) n hn
    exact ⟨g, h, h'⟩

@[instance_reducible]
def objT (R : Arith) : TFun R.B R.C where
  toAF := R.obj
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

/-- Bundles and generic arrows. -/
@[instance_reducible]
def GB (R : Arith) : Ac where
  Carrier := R.Bundle
  Hom X Y := Mor X.gen Y.gen
  id X := aid X.gen
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := 0
  id_zero := Mor.aid_zero _
  plus := Bundle.bip
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  inl_fst _ _ := bip.inl_fst ..
  inl_snd _ _ := bip.inl_snd ..
  inr_fst _ _ := bip.inr_fst ..
  inr_snd _ _ := bip.inr_snd ..
  total _ _ := bip.total ..

@[instance_reducible]
def Bundle.inGB (A : R.Bundle) : R.GB := A

@[instance_reducible]
def gb (R : Arith) : AF R.GB R.G where
  obj := Bundle.gen
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def isoGB {X Y : R.GB} (e : IsoA (R.gb X) (R.gb Y)) : IsoA X Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

instance : Tensor R.GB where
  tObj := Bundle.tensor
  tMap f g := R.gb.map f ⊗ₐ R.gb.map g
  tMap_aid X Y := SemTensor.tMap_aid (R.gb X) (R.gb Y)
  tMap_seq f f' g g' := SemTensor.tMap_seq (R.gb.map f) (R.gb.map f') (R.gb.map g) (R.gb.map g')
  add_tMap f f' g := SemTensor.add_tMap (R.gb.map f) (R.gb.map f') (R.gb.map g)
  tMap_add f g g' := SemTensor.tMap_add (R.gb.map f) (R.gb.map g) (R.gb.map g')
  tAssoc X Y Z := isoGB (tAssoc (R.gb X) (R.gb Y) (R.gb Z))
  tBraid X Y := isoGB (tBraid (R.gb X) (R.gb Y))
  tUnit := R.unit
  tLUnit X := isoGB (tLUnit (R.gb X))
  tRUnit X := isoGB (tRUnit (R.gb X))
  tAssoc_nat f g h := tAssoc_nat (R.gb.map f) (R.gb.map g) (R.gb.map h)
  tBraid_nat f g := tBraid_nat (R.gb.map f) (R.gb.map g)
  tPentagon W X Y Z := tPentagon (R.gb W) (R.gb X) (R.gb Y) (R.gb Z)
  tSymmetry X Y := tSymmetry (R.gb X) (R.gb Y)
  tHexagon X Y Z := tHexagon (R.gb X) (R.gb Y) (R.gb Z)
  tLUnit_nat f := tLUnit_nat (R.gb.map f)
  tRUnit_nat f := tRUnit_nat (R.gb.map f)
  tTriangle X Y := tTriangle (R.gb X) (R.gb Y)

instance : QLinear R.GB where
  isIso_nsmul_aid X n hn := by
    obtain ⟨g, h, h'⟩ := QLinear.isIso_nsmul_aid (R.gb X) n hn
    exact ⟨g, h, h'⟩

@[instance_reducible]
def gbT (R : Arith) : TFun R.GB R.G where
  toAF := R.gb
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

@[instance_reducible]
def gen (R : Arith) : AF R.B R.G where
  obj := Bundle.gen
  map := fun {A B} => Bundle.map A B
  map_aid := Bundle.map_aid
  map_seq := fun {A B C} => Bundle.map_seq A B C
  map_add := fun {A B} => Bundle.map_add A B

@[instance_reducible]
def weaken (R : Arith) : AF R.B R.GB where
  obj A := A
  map f := R.gen.map f
  map_aid := R.gen.map_aid
  map_seq := R.gen.map_seq
  map_add := R.gen.map_add

@[instance_reducible]
def genT (R : Arith) : TFun R.B R.G where
  toAF := R.gen
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat := by
    intro A B C D f g
    apply StrictTFun.mul_nat
    exact Bundle.map_tensor A C B D f g
  assoc X Y Z := by apply StrictTFun.assoc; exact Bundle.map_tAssoc_hom X Y Z
  braid X Y := by apply StrictTFun.braid; exact Bundle.map_tBraid_hom X Y
  lunit X := by apply StrictTFun.lunit; exact Bundle.map_tLUnit_hom X
  runit X := by apply StrictTFun.runit; exact Bundle.map_tRUnit_hom X

@[instance_reducible]
def weakenT (R : Arith) : TFun R.B R.GB where
  toAF := R.weaken
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat := by
    intro A B C D f g
    apply StrictTFun.mul_nat
    exact Bundle.map_tensor A C B D f g
  assoc X Y Z := by apply StrictTFun.assoc; exact Bundle.map_tAssoc_hom X Y Z
  braid X Y := by apply StrictTFun.braid; exact Bundle.map_tBraid_hom X Y
  lunit X := by apply StrictTFun.lunit; exact Bundle.map_tLUnit_hom X
  runit X := by apply StrictTFun.runit; exact Bundle.map_tRUnit_hom X

variable (R)

theorem faithful_obj : R.obj.Faithful := fun _ _ _ _ h => h
theorem full_obj : R.obj.Full := fun _ _ f => ⟨f, rfl⟩
theorem faithful_gb : R.gb.Faithful := fun _ _ _ _ h => h
theorem full_gb : R.gb.Full := fun _ _ f => ⟨f, rfl⟩
theorem faithful_gen : R.gen.Faithful :=
  fun A B _ _ h => Bundle.map_injective A B h
theorem faithful_weaken : R.weaken.Faithful :=
  fun A B _ _ h => Bundle.map_injective A B h

def genericIso : AI (R.obj.seq R.η) R.gen where
  app := Bundle.iso
  natural := fun {A B} f => (Bundle.iso_seq_map A B f).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
