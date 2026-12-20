module
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Symmetric monoidal categories (not necessarily additive)

Mirrors the operations in `OAI.NumberTheory.BSD.Cat.Tensor`, for use throughout the
n-ary wiring API. `C : SMC` itself is a bare category; equip with
`[C.Tensor]`. `open SMC SMC.Obj` for definitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat
universe u v

set_option linter.checkUnivs false in
structure SMC where
  Obj : Type u
  Hom' : Obj → Obj → Type v
  id' (X : Obj) : Hom' X X
  comp' {X Y Z : Obj} : Hom' Y Z → Hom' X Y → Hom' X Z
  id_comp' {X Y : Obj} (f : Hom' X Y) : comp' (id' Y) f = f
  comp_id' {X Y : Obj} (f : Hom' X Y) : comp' f (id' X) = f
  assoc' {W X Y Z : Obj} (h : Hom' Y Z) (g : Hom' X Y) (f : Hom' W X) :
    comp' (comp' h g) f = comp' h (comp' g f)

namespace SMC
section Cat
variable {C : SMC} {W X Y Z : C.Obj}

@[implicit_reducible] def Obj.Hom (X Y : C.Obj) : Type _ := C.Hom' X Y

scoped infixr:25 " ⟶ˢ " => Obj.Hom

def Obj.id (X : C.Obj) : X ⟶ˢ X := C.id' X

def Obj.Hom.comp (g : Y ⟶ˢ Z) (f : X ⟶ˢ Y) : X ⟶ˢ Z := C.comp' g f

scoped infixr:70 " ∘ˢ " => Obj.Hom.comp

@[simp] theorem Obj.Hom.id_comp (f : X ⟶ˢ Y) : Y.id ∘ˢ f = f := C.id_comp' f
@[simp] theorem Obj.Hom.comp_id (f : X ⟶ˢ Y) : f ∘ˢ X.id = f := C.comp_id' f
@[simp] theorem Obj.Hom.assoc (h : Y ⟶ˢ Z) (g : X ⟶ˢ Y) (f : W ⟶ˢ X) :
    (h ∘ˢ g) ∘ˢ f = h ∘ˢ g ∘ˢ f := C.assoc' h g f

structure Obj.Iso (X Y : C.Obj) where
  hom : X ⟶ˢ Y
  inv : Y ⟶ˢ X
  inv_hom : inv ∘ˢ hom = X.id
  hom_inv : hom ∘ˢ inv = Y.id

scoped infixr:25 " ≅ˢ " => Obj.Iso

namespace Obj.Iso

attribute [simp] inv_hom hom_inv

@[simp] theorem inv_hom_assoc (e : X ≅ˢ Y) (f : W ⟶ˢ X) :
    e.inv ∘ˢ e.hom ∘ˢ f = f := by rw [← Hom.assoc, inv_hom, Hom.id_comp]
@[simp] theorem hom_inv_assoc (e : X ≅ˢ Y) (f : W ⟶ˢ Y) :
    e.hom ∘ˢ e.inv ∘ˢ f = f := by rw [← Hom.assoc, hom_inv, Hom.id_comp]

theorem cancel_left (e : X ≅ˢ Y) {f g : W ⟶ˢ X}
    (h : e.hom ∘ˢ f = e.hom ∘ˢ g) : f = g := by
  simpa using congrArg (e.inv ∘ˢ ·) h
theorem cancel_right (e : X ≅ˢ Y) {f g : Y ⟶ˢ Z}
    (h : f ∘ˢ e.hom = g ∘ˢ e.hom) : f = g := by
  simpa using congrArg (· ∘ˢ e.inv) h

@[ext] theorem ext {d e : X ≅ˢ Y} (h : d.hom = e.hom) : d = e := by
  have hi : d.inv = e.inv := d.cancel_left (by rw [d.hom_inv, h, e.hom_inv])
  cases d; cases e; cases h; cases hi; rfl

def refl (X : C.Obj) : X ≅ˢ X := ⟨X.id, X.id, Hom.comp_id _, Hom.comp_id _⟩
def symm (e : X ≅ˢ Y) : Y ≅ˢ X := ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩
def trans (d : X ≅ˢ Y) (e : Y ≅ˢ Z) : X ≅ˢ Z :=
  ⟨e.hom ∘ˢ d.hom, d.inv ∘ˢ e.inv, by simp, by simp⟩
@[simp] theorem refl_hom (X : C.Obj) : (refl X).hom = X.id := rfl
@[simp] theorem refl_inv (X : C.Obj) : (refl X).inv = X.id := rfl
@[simp] theorem symm_hom (e : X ≅ˢ Y) : e.symm.hom = e.inv := rfl
@[simp] theorem symm_inv (e : X ≅ˢ Y) : e.symm.inv = e.hom := rfl
@[simp] theorem trans_hom (d : X ≅ˢ Y) (e : Y ≅ˢ Z) : (d.trans e).hom = e.hom ∘ˢ d.hom := rfl
@[simp] theorem trans_inv (d : X ≅ˢ Y) (e : Y ≅ˢ Z) : (d.trans e).inv = d.inv ∘ˢ e.inv := rfl

end Obj.Iso
end Cat

open Obj

section
variable {C : SMC} (obj : C.Obj → C.Obj → C.Obj) (unit : C.Obj)
  (map : ∀ {X X' Y Y'}, (X ⟶ˢ X') → (Y ⟶ˢ Y') → (obj X Y ⟶ˢ obj X' Y'))

/-- Choice of recursive operation, for definitional equality. -/
structure FoldMap where
  op {n : ℕ} {X Y : Fin n → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    packFold obj unit X ⟶ˢ packFold obj unit Y
  zero {X Y : Fin 0 → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) : op f = unit.id
  succ {n : ℕ} {X Y : Fin (n+1) → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    op f = map (f 0) (op fun i => f i.succ)

include map in
def mkFoldMap : FoldMap obj unit map :=
  let op : ∀ {n : ℕ} {X Y : Fin n → C.Obj}, (∀ i, X i ⟶ˢ Y i) →
      (packFold obj unit X ⟶ˢ packFold obj unit Y) :=
    @Nat.rec
      (fun n => ∀ {X Y : Fin n → C.Obj}, (∀ i, X i ⟶ˢ Y i) →
        (packFold obj unit X ⟶ˢ packFold obj unit Y))
      (fun _ => unit.id)
      (fun _ tail {_ _} f => map (f 0) (tail fun i => f i.succ))
  ⟨op, fun _ => rfl, fun _ => rfl⟩

end

class Tensor (C : SMC) where
  obj : C.Obj → C.Obj → C.Obj
  unit : C.Obj
  map {X X' Y Y' : C.Obj} : (X ⟶ˢ X') → (Y ⟶ˢ Y') → (obj X Y ⟶ˢ obj X' Y')
  assoc (X Y Z : C.Obj) : obj (obj X Y) Z ≅ˢ obj X (obj Y Z)
  braid (X Y : C.Obj) : obj X Y ≅ˢ obj Y X
  unitLeft (X : C.Obj) : obj unit X ≅ˢ X
  unitRight (X : C.Obj) : obj X unit ≅ˢ X

  map_id (X Y : C.Obj) : map X.id Y.id = (obj X Y).id
  map_comp {X X' X'' Y Y' Y'' : C.Obj} (f' : X' ⟶ˢ X'') (f : X ⟶ˢ X') (g' : Y' ⟶ˢ Y'') (g : Y ⟶ˢ Y') :
    map (f' ∘ˢ f) (g' ∘ˢ g) = map f' g' ∘ˢ map f g
  assoc_nat {X X' Y Y' Z Z' : C.Obj} (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (h : Z ⟶ˢ Z') :
    (assoc X' Y' Z').hom ∘ˢ map (map f g) h = map f (map g h) ∘ˢ (assoc X Y Z).hom
  braid_nat {X X' Y Y' : C.Obj} (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (braid X' Y').hom ∘ˢ map f g = map g f ∘ˢ (braid X Y).hom
  unitLeft_nat {X X' : C.Obj} (f : X ⟶ˢ X') :
    (unitLeft X').hom ∘ˢ map unit.id f = f ∘ˢ (unitLeft X).hom
  unitRight_nat {X X' : C.Obj} (f : X ⟶ˢ X') :
    (unitRight X').hom ∘ˢ map f unit.id = f ∘ˢ (unitRight X).hom

  pentagon (W X Y Z : C.Obj) :
    map W.id (assoc X Y Z).hom ∘ˢ (assoc W (obj X Y) Z).hom ∘ˢ map (assoc W X Y).hom Z.id =
    (assoc W X (obj Y Z)).hom ∘ˢ (assoc (obj W X) Y Z).hom
  triangle (X Y : C.Obj) :
    map X.id (unitLeft Y).hom ∘ˢ (assoc X unit Y).hom = map (unitRight X).hom Y.id
  symmetry (X Y : C.Obj) :
    (braid Y X).hom ∘ˢ (braid X Y).hom = (obj X Y).id
  hexagon (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ˢ (braid X (obj Y Z)).hom ∘ˢ (assoc X Y Z).hom =
    map Y.id (braid X Z).hom ∘ˢ (assoc Y X Z).hom ∘ˢ map (braid X Y).hom Z.id

  /-- Chosen presentations for finite products, to make object transport
  along subcategory inclusions definitionally strict if desired. -/
  packData {n : ℕ} (X : Fin n → C.Obj) :
      Σ Y, packFold obj unit X ≅ˢ Y :=
    ⟨_, Iso.refl _⟩
  foldMap : FoldMap obj unit map := mkFoldMap _ _ _

variable {C : SMC} {D : SMC} [C.Tensor] [D.Tensor]
variable {X X' X'' Y Y' Y'' Z Z' : C.Obj}

@[implicit_reducible] def Obj.tens (X Y : C.Obj) : C.Obj := Tensor.obj X Y
@[implicit_reducible] def unit (C : SMC) [C.Tensor] : C.Obj := Tensor.unit

scoped infixr:72 " ⊗ˢ " => Obj.tens

def Obj.Hom.tens (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    X ⊗ˢ Y ⟶ˢ X' ⊗ˢ Y' := Tensor.map f g

scoped infixr:72 " ⊗ʰ " => Obj.Hom.tens

namespace Obj

/-- A chosen n-ary presentation. -/
@[implicit_reducible] def pack {n : ℕ} (X : Fin n → C.Obj) : C.Obj :=
  (Tensor.packData X).1

@[implicit_reducible] def tensor {ι : Type*} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  pack fun i => X (enumFin ι i)

def assoc (X Y Z : C.Obj) : (X ⊗ˢ Y) ⊗ˢ Z ≅ˢ X ⊗ˢ Y ⊗ˢ Z := Tensor.assoc X Y Z
def braid (X Y : C.Obj) : X ⊗ˢ Y ≅ˢ Y ⊗ˢ X := Tensor.braid X Y
def unitLeft (X : C.Obj) : C.unit ⊗ˢ X ≅ˢ X := Tensor.unitLeft X
def unitRight (X : C.Obj) : X ⊗ˢ C.unit ≅ˢ X := Tensor.unitRight X

@[simp] theorem id_tens_id (X Y : C.Obj) : X.id ⊗ʰ Y.id = (X ⊗ˢ Y).id :=
  Tensor.map_id X Y

theorem Hom.tens_comp (f' : X' ⟶ˢ X'') (f : X ⟶ˢ X') (g' : Y' ⟶ˢ Y'') (g : Y ⟶ˢ Y') :
    (f' ∘ˢ f) ⊗ʰ (g' ∘ˢ g) = f' ⊗ʰ g' ∘ˢ f ⊗ʰ g :=
  Tensor.map_comp f' f g' g

theorem assoc_nat (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (h : Z ⟶ˢ Z') :
    (assoc X' Y' Z').hom ∘ˢ (f ⊗ʰ g) ⊗ʰ h = f ⊗ʰ g ⊗ʰ h ∘ˢ (assoc X Y Z).hom :=
  Tensor.assoc_nat f g h
theorem braid_nat (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (braid X' Y').hom ∘ˢ f ⊗ʰ g = g ⊗ʰ f ∘ˢ (braid X Y).hom :=
  Tensor.braid_nat f g
theorem unitLeft_nat (f : X ⟶ˢ X') :
    (unitLeft X').hom ∘ˢ C.unit.id ⊗ʰ f = f ∘ˢ (unitLeft X).hom :=
  Tensor.unitLeft_nat f
theorem unitRight_nat (f : X ⟶ˢ X') :
    (unitRight X').hom ∘ˢ f ⊗ʰ C.unit.id = f ∘ˢ (unitRight X).hom :=
  Tensor.unitRight_nat f

@[simp] theorem Hom.tens_comp_tens (f' : X' ⟶ˢ X'') (g' : Y' ⟶ˢ Y'')
    (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    f' ⊗ʰ g' ∘ˢ f ⊗ʰ g = (f' ∘ˢ f) ⊗ʰ (g' ∘ˢ g) := (tens_comp f' f g' g).symm

@[simp] theorem Hom.tens_comp_tens_assoc {W : C.Obj}
    (f' : X' ⟶ˢ X'') (g' : Y' ⟶ˢ Y'') (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (h : W ⟶ˢ X ⊗ˢ Y) :
    f' ⊗ʰ g' ∘ˢ f ⊗ʰ g ∘ˢ h = (f' ∘ˢ f) ⊗ʰ (g' ∘ˢ g) ∘ˢ h := by
  rw [← assoc, tens_comp_tens]

def Iso.tens (e : X ≅ˢ X') (f : Y ≅ˢ Y') : X ⊗ˢ Y ≅ˢ X' ⊗ˢ Y' :=
  ⟨e.hom ⊗ʰ f.hom, e.inv ⊗ʰ f.inv, by simp, by simp⟩

@[simp] theorem Iso.tens_hom (e : X ≅ˢ X') (f : Y ≅ˢ Y') :
    (e.tens f).hom = e.hom ⊗ʰ f.hom := rfl
@[simp] theorem Iso.tens_inv (e : X ≅ˢ X') (f : Y ≅ˢ Y') :
    (e.tens f).inv = e.inv ⊗ʰ f.inv := rfl

variable {n : ℕ} {ι : Type*} [Finite ι]

@[implicit_reducible] def fold (X : Fin n → C.Obj) : C.Obj := packFold tens C.unit X

def packFoldIso (X : Fin n → C.Obj) : fold X ≅ˢ pack X :=
  (Tensor.packData X).2

def Hom.fold {X Y : Fin n → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) : fold X ⟶ˢ fold Y :=
  Tensor.foldMap.op f

theorem Hom.fold_zero {X Y : Fin 0 → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.fold f = C.unit.id := Tensor.foldMap.zero f

theorem Hom.fold_succ {X Y : Fin (n+1) → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.fold f = f 0 ⊗ʰ Hom.fold (fun i => f i.succ) := Tensor.foldMap.succ f

def Hom.pack {X Y : Fin n → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) : pack X ⟶ˢ pack Y :=
  (packFoldIso Y).hom ∘ˢ Hom.fold f ∘ˢ (packFoldIso X).symm.hom

def Hom.tensor {X Y : ι → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) : tensor X ⟶ˢ tensor Y :=
  Hom.pack fun i => f (enumFin ι i)

def packZero (X : Fin 0 → C.Obj) : pack X ≅ˢ C.unit :=
  (packFoldIso X).symm

def packSucc (X : Fin (n+1) → C.Obj) :
    pack X ≅ˢ X 0 ⊗ˢ pack (fun i => X i.succ) :=
  (packFoldIso X).symm.trans ((Iso.refl (X 0)).tens (packFoldIso fun i => X i.succ))

end Obj

structure Fun (C : SMC) (D : SMC) where
  obj : C.Obj → D.Obj
  map {X Y : C.Obj} : (X ⟶ˢ Y) → (obj X ⟶ˢ obj Y)
  map_id (X : C.Obj) : map X.id = (obj X).id
  map_comp {X Y Z : C.Obj} (g : Y ⟶ˢ Z) (f : X ⟶ˢ Y) :
    map (g ∘ˢ f) = map g ∘ˢ map f

def Fun.mapIso {C : SMC} {D : SMC} (F : Fun C D) {X Y : C.Obj} (e : X ≅ˢ Y) :
    F.obj X ≅ˢ F.obj Y where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]

namespace Fun

class Monoidal (F : Fun C D) where
  tens (X Y : C.Obj) : F.obj (X ⊗ˢ Y) ≅ˢ F.obj X ⊗ˢ F.obj Y
  unit : F.obj C.unit ≅ˢ D.unit
  naturality {X X' Y Y' : C.Obj} (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (tens X' Y').hom ∘ˢ F.map (f ⊗ʰ g) = (F.map f) ⊗ʰ (F.map g) ∘ˢ (tens X Y).hom
  assoc (X Y Z : C.Obj) :
    (F.obj X).id ⊗ʰ (tens Y Z).hom ∘ˢ (tens X (Y ⊗ˢ Z)).hom ∘ˢ F.map (X.assoc Y Z).hom =
    ((F.obj X).assoc (F.obj Y) (F.obj Z)).hom ∘ˢ (tens X Y).hom ⊗ʰ (F.obj Z).id ∘ˢ
      (tens (X ⊗ˢ Y) Z).hom
  braid (X Y : C.Obj) :
    (tens Y X).hom ∘ˢ F.map (X.braid Y).hom =
    ((F.obj X).braid (F.obj Y)).hom ∘ˢ (tens X Y).hom
  unitLeft (X : C.Obj) :
    F.map X.unitLeft.hom =
    (F.obj X).unitLeft.hom ∘ˢ unit.hom ⊗ʰ (F.obj X).id ∘ˢ (tens C.unit X).hom
  unitRight (X : C.Obj) :
    F.map X.unitRight.hom =
    (F.obj X).unitRight.hom ∘ˢ (F.obj X).id ⊗ʰ unit.hom ∘ˢ (tens X C.unit).hom

variable (F : Fun C D) [F.Monoidal]

def tensIso (X Y : C.Obj) : F.obj (X ⊗ˢ Y) ≅ˢ F.obj X ⊗ˢ F.obj Y := Monoidal.tens X Y
def unitIso : F.obj C.unit ≅ˢ D.unit := Monoidal.unit

theorem tensIso_nat (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (F.tensIso X' Y').hom ∘ˢ F.map (f ⊗ʰ g) = (F.map f) ⊗ʰ (F.map g) ∘ˢ (F.tensIso X Y).hom :=
  Monoidal.naturality f g

variable {n : ℕ} {ι : Type*} [Finite ι]

def foldIso : {n : ℕ} → (X : Fin n → C.Obj) →
    (F.obj (fold X) ≅ˢ fold fun i => F.obj (X i))
  | 0, _ => F.unitIso
  | _+1, X =>
    (F.tensIso (X 0) (fold fun i => X i.succ)).trans
      ((Iso.refl _).tens (foldIso fun i => X i.succ))

def packIso (X : Fin n → C.Obj) : F.obj (pack X) ≅ˢ pack fun i => F.obj (X i) :=
  (F.mapIso (packFoldIso X).symm).trans ((F.foldIso X).trans (packFoldIso _))

def tensorIso (X : ι → C.Obj) : F.obj (tensor X) ≅ˢ tensor fun i => F.obj (X i) :=
  F.packIso _

end Fun
end SMC
end OAI.NumberTheory.BSD.Cat
