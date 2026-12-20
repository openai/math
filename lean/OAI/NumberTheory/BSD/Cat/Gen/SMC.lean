module
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.SMC.Stage

/-!
# SMC adapter for additive seeds

`S.smc` for the underlying bare category; tensor structure, `AddFun`s,
models, monoidal structures, all descend by forgetting additivity.
Conversions preserve the chosen presentations of n-ary tensor.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.Cat
open scoped OAI.NumberTheory.BSD.Cat.SMC

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

variable {S T : AddSeed} {C : Stage} {X Y : S.Obj}

@[implicit_reducible] def smc (S : AddSeed) : SMC where
  Obj := S.Obj
  Hom' := S.Hom
  id' := S.id
  comp' := S.comp
  id_comp' := S.id_comp
  comp_id' := S.comp_id
  assoc' := S.assoc

@[implicit_reducible] def sObj (S : AddSeed) (X : S.Obj) : S.smc.Obj := X

def Iso.toSMC (e : X ≅ₚ Y) : S.sObj X ≅ˢ S.sObj Y :=
  ⟨e.hom, e.inv, e.inv_hom, e.hom_inv⟩

def Iso.ofSMC (e : S.sObj X ≅ˢ S.sObj Y) : X ≅ₚ Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

@[simp] theorem Iso.toSMC_ofSMC (e : S.sObj X ≅ˢ S.sObj Y) :
    (ofSMC e).toSMC = e := rfl
@[simp] theorem Iso.ofSMC_toSMC (e : X ≅ₚ Y) :
    ofSMC e.toSMC = e := rfl

@[implicit_reducible] def AddFun.toSMC (F : S.AddFun T) : S.smc.Fun T.smc where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

@[implicit_reducible] def Model.toSMC (F : S.Model C) : S.smc.Fun C.smc where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

variable [S.Tensor] [T.Tensor] [C.Tensor] {n : ℕ}

@[implicit_reducible] def fold (S : AddSeed) [S.Tensor] (X : Fin n → S.Obj) : S.Obj :=
  packFold tens S.unit X

def packFoldIso (S : AddSeed) [S.Tensor] (X : Fin n → S.Obj) : S.fold X ≅ₚ S.pack X :=
  (Tensor.packData X).2

-- mirror Stage for definitional compatibility
def Hom.fold : {n : ℕ} → {X Y : Fin n → S.Obj} → (∀ i, X i ⟶ₚ Y i) →
    (S.fold X ⟶ₚ S.fold Y)
  | 0, _, _, _ => S.id S.unit
  | _+1, _, _, f => f 0 ⊗ₘₚ Hom.fold (fun i => f i.succ)

instance instSMCTensor : S.smc.Tensor where
  obj := tens
  unit := S.unit
  map := Hom.tens
  assoc X Y Z := (S.associator X Y Z).toSMC
  braid X Y := (S.braid X Y).toSMC
  unitLeft X := (S.unitLeft X).toSMC
  unitRight X := (S.unitRight X).toSMC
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
  packData X := ⟨S.pack X, (S.packFoldIso X).toSMC⟩
  foldMap := ⟨Hom.fold, fun _ => rfl, fun _ => rfl⟩

-- Diamond commutes definitionally; when comparing pack/tensor arrows,
-- may need `smartUnfolding false` due to recursive definitions of fold.
set_option smartUnfolding false in
theorem stage_smc_tensor : (instSMCTensor (S := C.toAddSeed)) = (inferInstance : C.smc.Tensor) := rfl

instance AddFun.instMonoidal_toSMC (F : S.AddFun T) [h : F.Monoidal] :
    F.toSMC.Monoidal where
  tens X Y := (h.tens X Y).toSMC
  unit := h.unit.toSMC
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

@[implicit_reducible] def AddFun.monoidalOfSMC (F : S.AddFun T) (h : F.toSMC.Monoidal) : F.Monoidal where
  tens X Y := Iso.ofSMC (h.tens X Y)
  unit := Iso.ofSMC h.unit
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

instance Model.instMonoidal_toSMC (F : S.Model C) [h : F.Monoidal] :
    F.toSMC.Monoidal where
  tens X Y := (h.tens X Y).toSMC
  unit := h.unit.toSMC
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

@[implicit_reducible] def Model.monoidalOfSMC (F : S.Model C) (h : F.toSMC.Monoidal) : F.Monoidal where
  tens X Y := Stage.Obj.Iso.ofSMC (h.tens X Y)
  unit := Stage.Obj.Iso.ofSMC h.unit
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight


set_option smartUnfolding false in
example (F : S.Model C) [F.Monoidal] :
    (inferInstance : F.toAddFun.toSMC.Monoidal) = (inferInstance : F.toSMC.Monoidal) := rfl

end OAI.NumberTheory.ShaFiniteness.AddSeed
