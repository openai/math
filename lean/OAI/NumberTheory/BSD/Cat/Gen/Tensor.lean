module
public import OAI.NumberTheory.BSD.Cat.Gen.Core
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Tensor products on additive seeds

Parallel to `Stage.Tensor`. No exactness assumed.
Notation scoped in `OAI.NumberTheory.ShaFiniteness.AddSeed`: `X ⊗ₚ Y` (objects), `f ⊗ₘₚ g` (morphisms).
Use explicit `S.associator X Y Z`, `S.braid X Y`, `S.unitLeft X`, etc.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.Cat

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

/-- Symmetric monoidal structure, bilinear (over ℤ). -/
class Tensor (C : AddSeed) where
  obj : C.Obj → C.Obj → C.Obj
  unit : C.Obj
  map {X X' Y Y' : C.Obj} : (X ⟶ₚ X') → (Y ⟶ₚ Y') → (obj X Y ⟶ₚ obj X' Y')
  assoc (X Y Z : C.Obj) : obj (obj X Y) Z ≅ₚ obj X (obj Y Z)
  braid (X Y : C.Obj) : obj X Y ≅ₚ obj Y X
  unitLeft (X : C.Obj) : obj unit X ≅ₚ X
  unitRight (X : C.Obj) : obj X unit ≅ₚ X

  map_id (X Y : C.Obj) : map (C.id X) (C.id Y) = C.id (obj X Y)
  map_comp {X X' X'' Y Y' Y'' : C.Obj} (f' : X' ⟶ₚ X'') (f : X ⟶ₚ X') (g' : Y' ⟶ₚ Y'') (g : Y ⟶ₚ Y') :
    map (f' ∘ₚ f) (g' ∘ₚ g) = map f' g' ∘ₚ map f g
  add_map {X X' Y Y' : C.Obj} (f f' : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    map (f + f') g = map f g + map f' g
  map_add {X X' Y Y' : C.Obj} (f : X ⟶ₚ X') (g g' : Y ⟶ₚ Y') :
    map f (g + g') = map f g + map f g'
  assoc_nat {X X' Y Y' Z Z' : C.Obj} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') (h : Z ⟶ₚ Z') :
    (assoc X' Y' Z').hom ∘ₚ map (map f g) h = map f (map g h) ∘ₚ (assoc X Y Z).hom
  braid_nat {X X' Y Y' : C.Obj} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (braid X' Y').hom ∘ₚ map f g = map g f ∘ₚ (braid X Y).hom
  unitLeft_nat {X X' : C.Obj} (f : X ⟶ₚ X') :
    (unitLeft X').hom ∘ₚ map (C.id unit) f = f ∘ₚ (unitLeft X).hom
  unitRight_nat {X X' : C.Obj} (f : X ⟶ₚ X') :
    (unitRight X').hom ∘ₚ map f (C.id unit) = f ∘ₚ (unitRight X).hom

  pentagon (W X Y Z : C.Obj) :
    map (C.id W) (assoc X Y Z).hom ∘ₚ (assoc W (obj X Y) Z).hom ∘ₚ map (assoc W X Y).hom (C.id Z) =
    (assoc W X (obj Y Z)).hom ∘ₚ (assoc (obj W X) Y Z).hom
  triangle (X Y : C.Obj) :
    map (C.id X) (unitLeft Y).hom ∘ₚ (assoc X unit Y).hom = map (unitRight X).hom (C.id Y)
  symmetry (X Y : C.Obj) :
    (braid Y X).hom ∘ₚ (braid X Y).hom = C.id (obj X Y)
  hexagon (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ₚ (braid X (obj Y Z)).hom ∘ₚ (assoc X Y Z).hom =
    map (C.id Y) (braid X Z).hom ∘ₚ (assoc Y X Z).hom ∘ₚ map (braid X Y).hom (C.id Z)

  /-- Chosen presentations for finite products, to make object transport
  along subcategory inclusions definitionally strict if desired. -/
  packData {n : ℕ} (X : Fin n → C.Obj) :
      Σ Y, packFold obj unit X ≅ₚ Y :=
    ⟨_, Iso.refl _⟩

variable {C : AddSeed} [C.Tensor]
variable {X X' X'' Y Y' Y'' Z Z' : C.Obj}

@[implicit_reducible] def tens (X Y : C.Obj) : C.Obj := Tensor.obj X Y
@[implicit_reducible] def unit (C : AddSeed) [C.Tensor] : C.Obj := Tensor.unit

scoped infixr:82 " ⊗ₚ " => ShaFiniteness.AddSeed.tens

def Hom.tens (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    X ⊗ₚ Y ⟶ₚ X' ⊗ₚ Y' := Tensor.map f g

scoped infixr:82 " ⊗ₘₚ " => ShaFiniteness.AddSeed.Hom.tens

variable (C)

/-- A chosen n-ary presentation. -/
@[implicit_reducible] def pack {n : ℕ} (X : Fin n → C.Obj) : C.Obj :=
  (Tensor.packData X).1

@[implicit_reducible] def tensor {ι : Type*} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  C.pack fun i => X (enumFin ι i)

def associator (X Y Z : C.Obj) : (X ⊗ₚ Y) ⊗ₚ Z ≅ₚ X ⊗ₚ Y ⊗ₚ Z := Tensor.assoc X Y Z
def braid (X Y : C.Obj) : X ⊗ₚ Y ≅ₚ Y ⊗ₚ X := Tensor.braid X Y
def unitLeft (X : C.Obj) : C.unit ⊗ₚ X ≅ₚ X := Tensor.unitLeft X
def unitRight (X : C.Obj) : X ⊗ₚ C.unit ≅ₚ X := Tensor.unitRight X

@[simp] theorem id_tens_id (X Y : C.Obj) : C.id X ⊗ₘₚ C.id Y = C.id (X ⊗ₚ Y) :=
  Tensor.map_id X Y

theorem tens_comp (f' : X' ⟶ₚ X'') (f : X ⟶ₚ X') (g' : Y' ⟶ₚ Y'') (g : Y ⟶ₚ Y') :
    (f' ∘ₚ f) ⊗ₘₚ (g' ∘ₚ g) = f' ⊗ₘₚ g' ∘ₚ f ⊗ₘₚ g :=
  Tensor.map_comp f' f g' g
theorem add_tens (f f' : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (f + f') ⊗ₘₚ g = f ⊗ₘₚ g + f' ⊗ₘₚ g :=
  Tensor.add_map f f' g
theorem tens_add (f : X ⟶ₚ X') (g g' : Y ⟶ₚ Y') :
    f ⊗ₘₚ (g + g') = f ⊗ₘₚ g + f ⊗ₘₚ g' :=
  Tensor.map_add f g g'

theorem assoc_nat (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') (h : Z ⟶ₚ Z') :
    (C.associator X' Y' Z').hom ∘ₚ (f ⊗ₘₚ g) ⊗ₘₚ h = f ⊗ₘₚ g ⊗ₘₚ h ∘ₚ (C.associator X Y Z).hom :=
  Tensor.assoc_nat f g h
theorem braid_nat (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (C.braid X' Y').hom ∘ₚ f ⊗ₘₚ g = g ⊗ₘₚ f ∘ₚ (C.braid X Y).hom :=
  Tensor.braid_nat f g
theorem unitLeft_nat (f : X ⟶ₚ X') :
    (C.unitLeft X').hom ∘ₚ C.id C.unit ⊗ₘₚ f = f ∘ₚ (C.unitLeft X).hom :=
  Tensor.unitLeft_nat f
theorem unitRight_nat (f : X ⟶ₚ X') :
    (C.unitRight X').hom ∘ₚ f ⊗ₘₚ C.id C.unit = f ∘ₚ (C.unitRight X).hom :=
  Tensor.unitRight_nat f

@[implicit_reducible] def tensLeft (X : C.Obj) : AddFun C C where
  obj Y := X ⊗ₚ Y
  map g := (C.id X) ⊗ₘₚ g
  map_id := C.id_tens_id X
  map_comp g' g := by simpa only [id_comp] using C.tens_comp (C.id X) (C.id X) g' g
  map_add := C.tens_add _

@[implicit_reducible] def tensRight (Y : C.Obj) : AddFun C C where
  obj X := X ⊗ₚ Y
  map f := f ⊗ₘₚ (C.id Y)
  map_id X := C.id_tens_id X Y
  map_comp f' f := by simpa only [id_comp] using C.tens_comp f' f (C.id Y) (C.id Y)
  map_add f f' := C.add_tens f f' _

variable {C}

def Iso.tens (e : X ≅ₚ X') (d : Y ≅ₚ Y') : X ⊗ₚ Y ≅ₚ X' ⊗ₚ Y' where
  hom := e.hom ⊗ₘₚ d.hom
  inv := e.inv ⊗ₘₚ d.inv
  hom_inv := by rw [← tens_comp, e.hom_inv, d.hom_inv, id_tens_id]
  inv_hom := by rw [← tens_comp, e.inv_hom, d.inv_hom, id_tens_id]

namespace AddFun

variable {D : AddSeed} [D.Tensor]

/-- Symmetric strong monoidal structure on an additive functor of seeds. -/
class Monoidal (F : AddFun C D) where
  tens (X Y : C.Obj) : F.obj (X ⊗ₚ Y) ≅ₚ F.obj X ⊗ₚ F.obj Y
  unit : F.obj C.unit ≅ₚ D.unit
  naturality {X X' Y Y' : C.Obj} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (tens X' Y').hom ∘ₚ F.map (f ⊗ₘₚ g) = (F.map f) ⊗ₘₚ (F.map g) ∘ₚ (tens X Y).hom
  assoc (X Y Z : C.Obj) :
    D.id (F.obj X) ⊗ₘₚ (tens Y Z).hom ∘ₚ (tens X (Y ⊗ₚ Z)).hom ∘ₚ F.map (C.associator X Y Z).hom =
    (D.associator (F.obj X) (F.obj Y) (F.obj Z)).hom ∘ₚ (tens X Y).hom ⊗ₘₚ D.id (F.obj Z) ∘ₚ
      (tens (X ⊗ₚ Y) Z).hom
  braid (X Y : C.Obj) :
    (tens Y X).hom ∘ₚ F.map (C.braid X Y).hom =
    (D.braid (F.obj X) (F.obj Y)).hom ∘ₚ (tens X Y).hom
  unitLeft (X : C.Obj) :
    F.map (C.unitLeft X).hom =
    (D.unitLeft (F.obj X)).hom ∘ₚ unit.hom ⊗ₘₚ D.id (F.obj X) ∘ₚ (tens C.unit X).hom
  unitRight (X : C.Obj) :
    F.map (C.unitRight X).hom =
    (D.unitRight (F.obj X)).hom ∘ₚ D.id (F.obj X) ⊗ₘₚ unit.hom ∘ₚ (tens X C.unit).hom

variable (F : AddFun C D) [F.Monoidal]

def tensIso (X Y : C.Obj) : F.obj (X ⊗ₚ Y) ≅ₚ F.obj X ⊗ₚ F.obj Y := Monoidal.tens X Y
def unitIso : F.obj C.unit ≅ₚ D.unit := Monoidal.unit

theorem tensIso_nat (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (F.tensIso X' Y').hom ∘ₚ F.map (f ⊗ₘₚ g) = (F.map f) ⊗ₘₚ (F.map g) ∘ₚ (F.tensIso X Y).hom :=
  Monoidal.naturality f g

end AddFun

namespace Model

variable {D : Stage} [D.Tensor]

/-- Symmetric strong monoidal structure on a model. -/
class Monoidal (F : Model C D) where
  tens (X Y : C.Obj) : F.obj (X ⊗ₚ Y) ≅ₒ F.obj X ⊗ₒ F.obj Y
  unit : F.obj C.unit ≅ₒ D.unit
  naturality {X X' Y Y' : C.Obj} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (tens X' Y').hom ∘ₒ F.map (f ⊗ₘₚ g) = (F.map f) ⊗ₕ (F.map g) ∘ₒ (tens X Y).hom
  assoc (X Y Z : C.Obj) :
    (F.obj X).id ⊗ₕ (tens Y Z).hom ∘ₒ (tens X (Y ⊗ₚ Z)).hom ∘ₒ F.map (C.associator X Y Z).hom =
    ((F.obj X).assoc (F.obj Y) (F.obj Z)).hom ∘ₒ (tens X Y).hom ⊗ₕ (F.obj Z).id ∘ₒ
      (tens (X ⊗ₚ Y) Z).hom
  braid (X Y : C.Obj) :
    (tens Y X).hom ∘ₒ F.map (C.braid X Y).hom =
    ((F.obj X).braid (F.obj Y)).hom ∘ₒ (tens X Y).hom
  unitLeft (X : C.Obj) :
    F.map (C.unitLeft X).hom =
    (F.obj X).unitLeft.hom ∘ₒ unit.hom ⊗ₕ (F.obj X).id ∘ₒ (tens C.unit X).hom
  unitRight (X : C.Obj) :
    F.map (C.unitRight X).hom =
    (F.obj X).unitRight.hom ∘ₒ (F.obj X).id ⊗ₕ unit.hom ∘ₒ (tens X C.unit).hom

variable (F : Model C D) [F.Monoidal]

def tensIso (X Y : C.Obj) : F.obj (X ⊗ₚ Y) ≅ₒ F.obj X ⊗ₒ F.obj Y := Monoidal.tens X Y
def unitIso : F.obj C.unit ≅ₒ D.unit := Monoidal.unit

theorem tensIso_nat (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (F.tensIso X' Y').hom ∘ₒ F.map (f ⊗ₘₚ g) = (F.map f) ⊗ₕ (F.map g) ∘ₒ (F.tensIso X Y).hom :=
  Monoidal.naturality f g

end Model

end OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.ShaFiniteness.Stage

instance instSeedTensor (C : Stage) [C.Tensor] : C.toAddSeed.Tensor where
  obj := Obj.tens
  unit := C.unit
  map := Obj.Hom.tens
  assoc X Y Z := (Obj.assoc X Y Z).toSeed
  braid X Y := (Obj.braid X Y).toSeed
  unitLeft X := (Obj.unitLeft X).toSeed
  unitRight X := (Obj.unitRight X).toSeed
  map_id := Tensor.map_id
  map_comp := Tensor.map_comp
  add_map := Tensor.add_map
  map_add := Tensor.map_add
  assoc_nat := Tensor.assoc_nat
  braid_nat := Tensor.braid_nat
  unitLeft_nat := Tensor.unitLeft_nat
  unitRight_nat := Tensor.unitRight_nat
  pentagon := Tensor.pentagon
  triangle := Tensor.triangle
  symmetry := Tensor.symmetry
  hexagon := Tensor.hexagon
  packData X := ⟨Obj.pack X, (Obj.packFoldIso X).toSeed⟩

end OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.ShaFiniteness

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {S : AddSeed} [S.Tensor]

instance Stage.AddFun.instMonoidal_toModel
    (F : Stage.AddFun C D) [h : F.Monoidal] : F.toModel.Monoidal where
  tens X Y := h.tens X Y
  unit := h.unit
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

instance AddSeed.Model.instMonoidal_toStage
    (F : AddSeed.Model C.toAddSeed D) [h : F.Monoidal] : F.toStage.Monoidal where
  tens X Y := h.tens X Y
  unit := h.unit
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

instance AddSeed.Model.instMonoidal_toAddFun
    (F : AddSeed.Model S D) [h : F.Monoidal] : F.toAddFun.Monoidal where
  tens X Y := (h.tens X Y).toSeed
  unit := h.unit.toSeed
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

instance AddSeed.AddFun.instMonoidal_toModel
    (F : AddSeed.AddFun S D.toAddSeed) [h : F.Monoidal] : F.toModel.Monoidal where
  tens X Y := (h.tens X Y).toStage
  unit := h.unit.toStage
  naturality := h.naturality
  assoc := h.assoc
  braid := h.braid
  unitLeft := h.unitLeft
  unitRight := h.unitRight

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

variable {S : AddSeed} [S.Tensor] {C D : Stage} [C.Tensor] [D.Tensor]
variable (M : S.Model C) [M.Monoidal]

def rightCut (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut) :
    (M.obj (X ⊗ₚ Y)).Cut :=
  (M.tensIso X Y).symm.hom.map ((M.obj Y).tensRight.cut U)

def leftCut (X : S.Obj) {Y : S.Obj} (V : (M.obj Y).Cut) :
    (M.obj (X ⊗ₚ Y)).Cut :=
  (M.tensIso X Y).symm.hom.map ((M.obj X).tensLeft.cut V)

namespace Extension

variable {M} {N : S.Model D} [N.Monoidal]

/-- `E.link` is monoidal. -/
structure Monoidal (E : M.Extension N) [E.F.Monoidal] : Prop where
  unit : (E.link S.unit).relIso E.F.unitLink M.unitIso N.unitIso
  tens (X Y : S.Obj) :
    (E.link (X ⊗ₚ Y)).relIso ((E.link X).tens (E.link Y)) (M.tensIso X Y) (N.tensIso X Y)

/-- `E.link` is compatible with right cylinders. -/
def Cyl (E : M.Extension N) : Prop :=
  ∀ (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut),
    (E.link (X ⊗ₚ Y)).cut (M.rightCut Y U) = N.rightCut Y ((E.link X).cut U)

end Extension
end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
