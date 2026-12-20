module
public import OAI.NumberTheory.BSD.Cat.SMC

/-!
# View a stage as an SMC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open BSD.Cat
open scoped SMC

variable {C D : Stage} {X Y : C.Obj}

@[implicit_reducible] def smc (C : Stage) : SMC where
  Obj := C.Obj
  Hom' := Obj.Hom
  id' := Obj.id
  comp' := Obj.Hom.comp
  id_comp' _ := rfl
  comp_id' _ := rfl
  assoc' _ _ _ := rfl

@[implicit_reducible] def Obj.sObj (X : C.Obj) : C.smc.Obj := X

def Obj.Iso.toSMC (e : X ≅ₒ Y) : X.sObj ≅ˢ Y.sObj :=
  ⟨e.hom, e.symm.hom, Obj.Hom.ext e.symm_apply_apply, Obj.Hom.ext e.apply_symm_apply⟩

def Obj.Iso.ofSMC {X Y : C.Obj} (e : X.sObj ≅ˢ Y.sObj) : X ≅ₒ Y where
  hom := e.hom
  bijective := by
    let f : X ⟶ₒ Y := e.hom
    let g : Y ⟶ₒ X := e.inv
    have h : Function.LeftInverse g f :=
      DFunLike.congr_fun (show g ∘ₒ f = X.id from e.inv_hom)
    have h' : Function.RightInverse g f :=
      DFunLike.congr_fun (show f ∘ₒ g = Y.id from e.hom_inv)
    exact ⟨h.injective, h'.surjective⟩

@[simp] theorem Obj.Iso.ofSMC_toSMC (e : X ≅ₒ Y) : ofSMC e.toSMC = e := rfl
@[simp] theorem Obj.Iso.toSMC_ofSMC (e : X.sObj ≅ˢ Y.sObj) : (ofSMC e).toSMC = e :=
  SMC.Obj.Iso.ext rfl

@[implicit_reducible] def AddFun.toSMC (F : AddFun C D) : C.smc.Fun D.smc where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

variable [C.Tensor] [D.Tensor]

instance : C.smc.Tensor where
  obj := Obj.tens
  unit := C.unit
  map := Obj.Hom.tens
  assoc X Y Z := (Obj.assoc X Y Z).toSMC
  braid X Y := (Obj.braid X Y).toSMC
  unitLeft X := (Obj.unitLeft X).toSMC
  unitRight X := (Obj.unitRight X).toSMC
  map_id := Tensor.map_id
  map_comp := Tensor.map_comp
  assoc_nat := Tensor.assoc_nat
  braid_nat := Tensor.braid_nat
  unitLeft_nat := Tensor.unitLeft_nat
  unitRight_nat := Tensor.unitRight_nat
  pentagon := Tensor.pentagon
  triangle := Tensor.triangle
  symmetry := Tensor.symmetry
  hexagon := Tensor.hexagon
  packData X := ⟨Obj.pack X, (Obj.packFoldIso X).toSMC⟩
  foldMap := ⟨Obj.Hom.fold, fun _ => rfl, fun _ => rfl⟩

instance (F : AddFun C D) [F.Monoidal] : F.toSMC.Monoidal where
  tens X Y := (F.tensIso X Y).toSMC
  unit := F.unitIso.toSMC
  naturality := F.tensIso_nat
  assoc := AddFun.Monoidal.assoc (F := F)
  braid := AddFun.Monoidal.braid (F := F)
  unitLeft := AddFun.Monoidal.unitLeft (F := F)
  unitRight := AddFun.Monoidal.unitRight (F := F)

theorem smc_tensor {ι : Type*} [Finite ι] {X Y : ι → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    SMC.Obj.Hom.tensor (X := fun i => (X i).sObj) (Y := fun i => (Y i).sObj) f = Obj.Hom.tensor f :=
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage
