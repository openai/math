module
public import OAI.NumberTheory.BSD.Cat.SMC.Unit

/-!
# Binary products of symmetric monoidal categories

The `pack` on the product is the default (`fold`); no definitional
promises about interaction with the chosen `pack`s of the factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

@[implicit_reducible] def prod (C : SMC) (D : SMC) : SMC where
  Obj := C.Obj × D.Obj
  Hom' X Y := (X.1 ⟶ˢ Y.1) × (X.2 ⟶ˢ Y.2)
  id' X := (X.1.id, X.2.id)
  comp' g f := (g.1 ∘ˢ f.1, g.2 ∘ˢ f.2)
  id_comp' _ := Prod.ext (Hom.id_comp _) (Hom.id_comp _)
  comp_id' _ := Prod.ext (Hom.comp_id _) (Hom.comp_id _)
  assoc' _ _ _ := Prod.ext (Hom.assoc ..) (Hom.assoc ..)

variable {C : SMC} {D : SMC} {E : SMC}

/-- Assemble an iso from components. -/
def isoProd {X Y : (C.prod D).Obj} (e : X.1 ≅ˢ Y.1) (f : X.2 ≅ˢ Y.2) : X ≅ˢ Y where
  hom := (e.hom, f.hom)
  inv := (e.inv, f.inv)
  inv_hom := Prod.ext e.inv_hom f.inv_hom
  hom_inv := Prod.ext e.hom_inv f.hom_inv

@[implicit_reducible] def fst (C : SMC) (D : SMC) : Fun (C.prod D) C where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible] def snd (C : SMC) (D : SMC) : Fun (C.prod D) D where
  obj X := X.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible] def Fun.pair (F : Fun E C) (G : Fun E D) : Fun E (C.prod D) where
  obj X := (F.obj X, G.obj X)
  map f := (F.map f, G.map f)
  map_id X := Prod.ext (F.map_id X) (G.map_id X)
  map_comp g f := Prod.ext (F.map_comp g f) (G.map_comp g f)

variable [C.Tensor] [D.Tensor]

instance : (C.prod D).Tensor where
  obj X Y := (X.1 ⊗ˢ Y.1, X.2 ⊗ˢ Y.2)
  unit := (C.unit, D.unit)
  map f g := (f.1 ⊗ʰ g.1, f.2 ⊗ʰ g.2)
  assoc _ _ _ := isoProd (assoc ..) (assoc ..)
  braid _ _ := isoProd (braid ..) (braid ..)
  unitLeft _ := isoProd (unitLeft _) (unitLeft _)
  unitRight _ := isoProd (unitRight _) (unitRight _)
  map_id _ _ := Prod.ext (Tensor.map_id ..) (Tensor.map_id ..)
  map_comp _ _ _ _ := Prod.ext (Tensor.map_comp ..) (Tensor.map_comp ..)
  assoc_nat _ _ _ := Prod.ext (Tensor.assoc_nat ..) (Tensor.assoc_nat ..)
  braid_nat _ _ := Prod.ext (Tensor.braid_nat ..) (Tensor.braid_nat ..)
  unitLeft_nat _ := Prod.ext (Tensor.unitLeft_nat ..) (Tensor.unitLeft_nat ..)
  unitRight_nat _ := Prod.ext (Tensor.unitRight_nat ..) (Tensor.unitRight_nat ..)
  pentagon _ _ _ _ := Prod.ext (Tensor.pentagon ..) (Tensor.pentagon ..)
  triangle _ _ := Prod.ext (Tensor.triangle ..) (Tensor.triangle ..)
  symmetry _ _ := Prod.ext (Tensor.symmetry ..) (Tensor.symmetry ..)
  hexagon _ _ _ := Prod.ext (Tensor.hexagon ..) (Tensor.hexagon ..)

instance : (C.fst D).Monoidal where
  tens _ _ := .refl _
  unit := .refl _
  naturality _ _ := by simp; rfl
  assoc _ _ _ := by simp; exact (Hom.comp_id _).symm
  braid _ _ := by simp; rfl
  unitLeft _ := by simp; exact (Hom.comp_id _).symm
  unitRight _ := by simp; exact (Hom.comp_id _).symm

instance : (C.snd D).Monoidal where
  tens _ _ := .refl _
  unit := .refl _
  naturality _ _ := by simp; rfl
  assoc _ _ _ := by simp; exact (Hom.comp_id _).symm
  braid _ _ := by simp; rfl
  unitLeft _ := by simp; exact (Hom.comp_id _).symm
  unitRight _ := by simp; exact (Hom.comp_id _).symm

instance [E.Tensor] (F : Fun E C) (G : Fun E D) [h : F.Monoidal] [k : G.Monoidal] :
    (F.pair G).Monoidal where
  tens X Y := isoProd (h.tens X Y) (k.tens X Y)
  unit := isoProd h.unit k.unit
  naturality f g := Prod.ext (h.naturality f g) (k.naturality f g)
  assoc X Y Z := Prod.ext (h.assoc X Y Z) (k.assoc X Y Z)
  braid X Y := Prod.ext (h.braid X Y) (k.braid X Y)
  unitLeft X := Prod.ext (h.unitLeft X) (k.unitLeft X)
  unitRight X := Prod.ext (h.unitRight X) (k.unitRight X)

@[implicit_reducible] def toUnit (C : SMC) (D : SMC) [D.Tensor] : Fun C D where
  obj _ := D.unit
  map _ := D.unit.id
  map_id _ := rfl
  map_comp _ _ := (Hom.id_comp _).symm

instance : (C.toUnit D).Monoidal where
  tens _ _ := D.unit.unitRight.symm
  unit := .refl _
  naturality _ _ := by simp [toUnit]
  assoc _ _ _ := by
    simp only [toUnit, Iso.symm_hom, Hom.comp_id]
    rw [coact_unit, Hom.assoc]
  braid _ _ := by simp [toUnit, unit_braid_unit]
  unitLeft _ := by simp [toUnit, unitLeft_unit]
  unitRight _ := by simp [toUnit]

end OAI.NumberTheory.BSD.Cat.SMC
