module

public import Mathlib.SetTheory.Cardinal.NatCard
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Tensor products on stages

See also n-ary operations (via coherence), grid rules, etc., downstream.
Convention: `F.tensIso X Y : F(X ⊗ₒ Y) ≅ₒ FX ⊗ₒ FY`. Composition notation
`g ∘ₒ f` (f first) binds more weakly than `⊗ₕ`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Cat

universe u

/-- Underlying-list product for comparing n-ary presentations. -/
def packFold {O : Type u} (tensor : O → O → O) (unit : O) : {n : ℕ} → (Fin n → O) → O
  | 0, _ => unit
  | _+1, X => tensor (X 0) (packFold tensor unit fun i => X i.succ)

def enumFin (ι : Type u) [Finite ι] : Fin (Nat.card ι) ≃ ι :=
  (Finite.equivFin ι).symm

end OAI.NumberTheory.BSD.Cat
open OAI.NumberTheory.BSD.Cat

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

/-- Symmetric monoidal structure; bilinear (over ℤ), right exact.
Volume behavior, flatness, scalar actions, ... are separate properties. -/
class Tensor (C : Stage) where
  obj : C.Obj → C.Obj → C.Obj
  unit : C.Obj
  map {X X' Y Y' : C.Obj} : (X ⟶ₒ X') → (Y ⟶ₒ Y') → (obj X Y ⟶ₒ obj X' Y')
  assoc (X Y Z : C.Obj) : obj (obj X Y) Z ≅ₒ obj X (obj Y Z)
  braid (X Y : C.Obj) : obj X Y ≅ₒ obj Y X
  unitLeft (X : C.Obj) : obj unit X ≅ₒ X
  unitRight (X : C.Obj) : obj X unit ≅ₒ X

  map_id (X Y : C.Obj) : map X.id Y.id = (obj X Y).id
  map_comp {X X' X'' Y Y' Y'' : C.Obj} (f' : X' ⟶ₒ X'') (f : X ⟶ₒ X') (g' : Y' ⟶ₒ Y'') (g : Y ⟶ₒ Y') :
    map (f' ∘ₒ f) (g' ∘ₒ g) = map f' g' ∘ₒ map f g
  add_map {X X' Y Y' : C.Obj} (f f' : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    map (f + f') g = map f g + map f' g
  map_add {X X' Y Y' : C.Obj} (f : X ⟶ₒ X') (g g' : Y ⟶ₒ Y') :
    map f (g + g') = map f g + map f g'
  assoc_nat {X X' Y Y' Z Z' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    (assoc X' Y' Z').hom ∘ₒ map (map f g) h = map f (map g h) ∘ₒ (assoc X Y Z).hom
  braid_nat {X X' Y Y' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (braid X' Y').hom ∘ₒ map f g = map g f ∘ₒ (braid X Y).hom
  unitLeft_nat {X X' : C.Obj} (f : X ⟶ₒ X') :
    (unitLeft X').hom ∘ₒ map unit.id f = f ∘ₒ (unitLeft X).hom
  unitRight_nat {X X' : C.Obj} (f : X ⟶ₒ X') :
    (unitRight X').hom ∘ₒ map f unit.id = f ∘ₒ (unitRight X).hom

  pentagon (W X Y Z : C.Obj) :
    map W.id (assoc X Y Z).hom ∘ₒ (assoc W (obj X Y) Z).hom ∘ₒ map (assoc W X Y).hom Z.id =
    (assoc W X (obj Y Z)).hom ∘ₒ (assoc (obj W X) Y Z).hom
  triangle (X Y : C.Obj) :
    map X.id (unitLeft Y).hom ∘ₒ (assoc X unit Y).hom = map (unitRight X).hom Y.id
  symmetry (X Y : C.Obj) :
    (braid Y X).hom ∘ₒ (braid X Y).hom = (obj X Y).id
  hexagon (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ₒ (braid X (obj Y Z)).hom ∘ₒ (assoc X Y Z).hom =
    map Y.id (braid X Z).hom ∘ₒ (assoc Y X Z).hom ∘ₒ map (braid X Y).hom Z.id

  rexact (X : C.Obj) {Y Y' Y'' : C.Obj} {g : Y ⟶ₒ Y'} {h : Y' ⟶ₒ Y''} :
    g.RExact h → (map X.id g).RExact (map X.id h)

  /-- Chosen presentations for finite products, to make object transport
  along subcategory inclusions definitionally strict if desired. -/
  packData {n : ℕ} (X : Fin n → C.Obj) :
      Σ Y, packFold obj unit X ≅ₒ Y :=
    ⟨_, Iso.refl _⟩

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {X X' X'' Y Y' Y'' Z Z' : C.Obj}

@[implicit_reducible] def Obj.tens (X Y : C.Obj) : C.Obj := Tensor.obj X Y
@[implicit_reducible] def unit (C : Stage) [C.Tensor] : C.Obj := Tensor.unit

infixr:72 " ⊗ₒ " => ShaFiniteness.Stage.Obj.tens

def Obj.Hom.tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    X ⊗ₒ Y ⟶ₒ X' ⊗ₒ Y' := Tensor.map f g

infixr:72 " ⊗ₕ " => ShaFiniteness.Stage.Obj.Hom.tens

namespace Obj

/-- A chosen n-ary presentation. -/
@[implicit_reducible] def pack {n : ℕ} (X : Fin n → C.Obj) : C.Obj :=
  (Tensor.packData X).1

@[implicit_reducible] def tensor {ι : Type*} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  pack fun i => X (enumFin ι i)

def assoc (X Y Z : C.Obj) : (X ⊗ₒ Y) ⊗ₒ Z ≅ₒ X ⊗ₒ Y ⊗ₒ Z := Tensor.assoc X Y Z
def braid (X Y : C.Obj) : X ⊗ₒ Y ≅ₒ Y ⊗ₒ X := Tensor.braid X Y
def unitLeft (X : C.Obj) : C.unit ⊗ₒ X ≅ₒ X := Tensor.unitLeft X
def unitRight (X : C.Obj) : X ⊗ₒ C.unit ≅ₒ X := Tensor.unitRight X

@[simp] theorem id_tens_id (X Y : C.Obj) : X.id ⊗ₕ Y.id = (X ⊗ₒ Y).id :=
  Tensor.map_id X Y

theorem Hom.tens_comp (f' : X' ⟶ₒ X'') (f : X ⟶ₒ X') (g' : Y' ⟶ₒ Y'') (g : Y ⟶ₒ Y') :
    (f' ∘ₒ f) ⊗ₕ (g' ∘ₒ g) = f' ⊗ₕ g' ∘ₒ f ⊗ₕ g :=
  Tensor.map_comp f' f g' g
theorem Hom.add_tens (f f' : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (f + f') ⊗ₕ g = f ⊗ₕ g + f' ⊗ₕ g :=
  Tensor.add_map f f' g
theorem Hom.tens_add (f : X ⟶ₒ X') (g g' : Y ⟶ₒ Y') :
    f ⊗ₕ (g + g') = f ⊗ₕ g + f ⊗ₕ g' :=
  Tensor.map_add f g g'

theorem assoc_nat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    (assoc X' Y' Z').hom ∘ₒ (f ⊗ₕ g) ⊗ₕ h = f ⊗ₕ g ⊗ₕ h ∘ₒ (assoc X Y Z).hom :=
  Tensor.assoc_nat f g h
theorem braid_nat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (braid X' Y').hom ∘ₒ f ⊗ₕ g = g ⊗ₕ f ∘ₒ (braid X Y).hom :=
  Tensor.braid_nat f g
theorem unitLeft_nat (f : X ⟶ₒ X') :
    (unitLeft X').hom ∘ₒ C.unit.id ⊗ₕ f = f ∘ₒ (unitLeft X).hom :=
  Tensor.unitLeft_nat f
theorem unitRight_nat (f : X ⟶ₒ X') :
    (unitRight X').hom ∘ₒ f ⊗ₕ C.unit.id = f ∘ₒ (unitRight X).hom :=
  Tensor.unitRight_nat f

@[implicit_reducible] def tensLeft (X : C.Obj) : AddFun C C where
  obj Y := X ⊗ₒ Y
  map g := X.id ⊗ₕ g
  map_id := id_tens_id X
  map_comp g' g := Hom.tens_comp X.id X.id g' g
  map_add := Hom.tens_add _

@[implicit_reducible] def tensRight (Y : C.Obj) : AddFun C C where
  obj X := X ⊗ₒ Y
  map f := f ⊗ₕ Y.id
  map_id X := id_tens_id X Y
  map_comp f' f := Hom.tens_comp f' f Y.id Y.id
  map_add f f' := Hom.add_tens f f' _

instance (X : C.Obj) : X.tensLeft.RExact where
  map_rexact := Tensor.rexact X

def Iso.tens (f : X ≅ₒ X') (g : Y ≅ₒ Y') : X ⊗ₒ Y ≅ₒ X' ⊗ₒ Y' where
  hom := f.hom ⊗ₕ g.hom
  bijective := by
    have L : (f.symm.hom ⊗ₕ g.symm.hom) ∘ₒ f.hom ⊗ₕ g.hom = (X ⊗ₒ Y).id := by
      rw [← Hom.tens_comp]
      rw [show f.symm.hom ∘ₒ f.hom = X.id from Hom.ext f.symm_apply_apply]
      rw [show g.symm.hom ∘ₒ g.hom = Y.id from Hom.ext g.symm_apply_apply]
      exact id_tens_id _ _
    have R : f.hom ⊗ₕ g.hom ∘ₒ (f.symm.hom ⊗ₕ g.symm.hom) = (X' ⊗ₒ Y').id := by
      rw [← Hom.tens_comp]
      rw [show f.hom ∘ₒ f.symm.hom = X'.id from Hom.ext f.apply_symm_apply]
      rw [show g.hom ∘ₒ g.symm.hom = Y'.id from Hom.ext g.apply_symm_apply]
      exact id_tens_id _ _
    have hl : Function.LeftInverse (f.symm.hom ⊗ₕ g.symm.hom) (f.hom ⊗ₕ g.hom) :=
      DFunLike.congr_fun L
    have hr : Function.RightInverse (f.symm.hom ⊗ₕ g.symm.hom) (f.hom ⊗ₕ g.hom) :=
      DFunLike.congr_fun R
    exact ⟨hl.injective, hr.surjective⟩

def Flat (X : C.Obj) : Prop := X.tensLeft.Exact

end Obj

class TensorFlat (C : Stage) [C.Tensor] : Prop where
  flat (X : C.Obj) : X.Flat

theorem Obj.flat [C.TensorFlat] (X : C.Obj) : X.Flat := TensorFlat.flat _

instance [C.TensorFlat] (X : C.Obj) : X.tensLeft.Exact := X.flat

class TensorVol (C : Stage) [C.Tensor] : Prop where
  vol_unit : C.unit.vol = 1
  vol_tens (X Y : C.Obj) : (X ⊗ₒ Y).vol = X.vol * Y.vol

attribute [simp] TensorVol.vol_unit TensorVol.vol_tens

namespace AddFun

/-- Symmetric strong monoidal structure on an additive functor.
No exactness (even right exactness) is required. -/
class Monoidal (F : AddFun C D) where
  tens (X Y : C.Obj) : F.obj (X ⊗ₒ Y) ≅ₒ F.obj X ⊗ₒ F.obj Y
  unit : F.obj C.unit ≅ₒ D.unit
  naturality {X X' Y Y' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (tens X' Y').hom ∘ₒ F.map (f ⊗ₕ g) = (F.map f) ⊗ₕ (F.map g) ∘ₒ (tens X Y).hom
  assoc (X Y Z : C.Obj) :
    (F.obj X).id ⊗ₕ (tens Y Z).hom ∘ₒ (tens X (Y ⊗ₒ Z)).hom ∘ₒ F.map (X.assoc Y Z).hom =
    ((F.obj X).assoc (F.obj Y) (F.obj Z)).hom ∘ₒ (tens X Y).hom ⊗ₕ (F.obj Z).id ∘ₒ
      (tens (X ⊗ₒ Y) Z).hom
  braid (X Y : C.Obj) :
    (tens Y X).hom ∘ₒ F.map (X.braid Y).hom =
    ((F.obj X).braid (F.obj Y)).hom ∘ₒ (tens X Y).hom
  unitLeft (X : C.Obj) :
    F.map X.unitLeft.hom =
    (F.obj X).unitLeft.hom ∘ₒ unit.hom ⊗ₕ (F.obj X).id ∘ₒ (tens C.unit X).hom
  unitRight (X : C.Obj) :
    F.map X.unitRight.hom =
    (F.obj X).unitRight.hom ∘ₒ (F.obj X).id ⊗ₕ unit.hom ∘ₒ (tens X C.unit).hom

variable (F : AddFun C D) [F.Monoidal]

def tensIso (X Y : C.Obj) : F.obj (X ⊗ₒ Y) ≅ₒ F.obj X ⊗ₒ F.obj Y := Monoidal.tens X Y
def unitIso : F.obj C.unit ≅ₒ D.unit := Monoidal.unit

theorem tensIso_nat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (F.tensIso X' Y').hom ∘ₒ F.map (f ⊗ₕ g) = (F.map f) ⊗ₕ (F.map g) ∘ₒ (F.tensIso X Y).hom :=
  Monoidal.naturality f g

def unitLink : F.Link C.unit D.unit := ⟨F.unitIso⟩

variable {F}

def Link.tens {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y) :
    F.Link (X ⊗ₒ Y) (x ⊗ₒ y) :=
  ⟨(F.tensIso X Y).trans (l.iso.tens m.iso)⟩

end AddFun

section Many
variable {n : ℕ} {ι : Type*} [Finite ι]

namespace Obj

@[implicit_reducible] def fold (X : Fin n → C.Obj) : C.Obj := packFold tens C.unit X

def packFoldIso (X : Fin n → C.Obj) : fold X ≅ₒ pack X :=
  (Tensor.packData X).2

def Hom.fold : {n : ℕ} → {X Y : Fin n → C.Obj} → (∀ i, X i ⟶ₒ Y i) →
    (fold X ⟶ₒ fold Y)
  | 0, _, _, _ => C.unit.id
  | _+1, _, _, f => f 0 ⊗ₕ Hom.fold (fun i => f i.succ)

def Hom.pack {X Y : Fin n → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) : pack X ⟶ₒ pack Y :=
  (packFoldIso Y).hom ∘ₒ Hom.fold f ∘ₒ (packFoldIso X).symm.hom

def Hom.tensor {X Y : ι → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) : tensor X ⟶ₒ tensor Y :=
  Hom.pack fun i => f (enumFin ι i)

def Iso.fold {X Y : Fin n → C.Obj} (e : ∀ i, X i ≅ₒ Y i) : fold X ≅ₒ fold Y where
  hom := Hom.fold fun i => (e i).hom
  bijective := by
    induction n with
    | zero => exact Function.bijective_id
    | succ n ih =>
      let f : Obj.fold (fun i : Fin n => X i.succ) ≅ₒ Obj.fold (fun i : Fin n => Y i.succ) :=
        ⟨_, ih (fun i => e i.succ)⟩
      exact ((e 0).tens f).bijective

def Iso.pack {X Y : Fin n → C.Obj} (e : ∀ i, X i ≅ₒ Y i) : pack X ≅ₒ pack Y where
  hom := Hom.pack fun i => (e i).hom
  bijective := ((packFoldIso X).symm.trans ((Iso.fold e).trans (packFoldIso Y))).bijective

def Iso.tensor {X Y : ι → C.Obj} (e : ∀ i, X i ≅ₒ Y i) : tensor X ≅ₒ tensor Y where
  hom := Hom.tensor fun i => (e i).hom
  bijective := (Iso.pack fun i => e (enumFin ι i)).bijective

end Obj

namespace AddFun
variable (F : AddFun C D) [F.Monoidal]

def foldIso : {n : ℕ} → (X : Fin n → C.Obj) →
    (F.obj (fold X) ≅ₒ fold fun i => F.obj (X i))
  | 0, _ => F.unitIso
  | _+1, X =>
    (F.tensIso (X 0) (fold fun i => X i.succ)).trans
      ((Iso.refl _).tens (foldIso fun i => X i.succ))

-- For this early def; downstream `mapIso` should coincide definitionally.
def forTensorIso {C D : Stage} (F : AddFun C D) {X Y : C.Obj} (e : X ≅ₒ Y) :
    F.obj X ≅ₒ F.obj Y where
  hom := F.map e.hom
  bijective := by
    have l : F.map e.symm.hom ∘ₒ F.map e.hom = (F.obj X).id := by
      rw [← F.map_comp, ← F.map_id]
      exact congrArg F.map (Hom.ext e.symm_apply_apply)
    have r : F.map e.hom ∘ₒ F.map e.symm.hom = (F.obj Y).id := by
      rw [← F.map_comp, ← F.map_id]
      exact congrArg F.map (Hom.ext e.apply_symm_apply)
    have hl : Function.LeftInverse (F.map e.symm.hom) (F.map e.hom) := DFunLike.congr_fun l
    have hr : Function.RightInverse (F.map e.symm.hom) (F.map e.hom) := DFunLike.congr_fun r
    exact ⟨hl.injective, hr.surjective⟩

def packIso (X : Fin n → C.Obj) : F.obj (pack X) ≅ₒ pack fun i => F.obj (X i) :=
  (F.forTensorIso (packFoldIso X).symm).trans ((F.foldIso X).trans (packFoldIso _))

def tensorIso (X : ι → C.Obj) : F.obj (tensor X) ≅ₒ tensor fun i => F.obj (X i) :=
  F.packIso _

variable {F}

def Link.pack {X : Fin n → C.Obj} {x : Fin n → D.Obj} (l : ∀ i, F.Link (X i) (x i)) :
    F.Link (pack X) (pack x) :=
  ⟨(F.packIso X).trans (Iso.pack fun i => (l i).iso)⟩

def Link.tensor {X : ι → C.Obj} {x : ι → D.Obj} (l : ∀ i, F.Link (X i) (x i)) :
    F.Link (tensor X) (tensor x) :=
  ⟨(F.tensorIso X).trans (Iso.tensor fun i => (l i).iso)⟩

end AddFun
end Many

end OAI.NumberTheory.ShaFiniteness.Stage
