module
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import OAI.NumberTheory.BSD.Cat.SMC.Prod
public import OAI.NumberTheory.BSD.Cat.SMC.Stage

/-!
# Linearization

For the construction of a transfer shape (see `OAI.NumberTheory.BSD.C06.Transfer.Shape`).
Given a category C (application: tiles) and preadditive category D
(application: coefficients), take pairs of objects, with morphisms
the formal linear combinations of C-arrows with coefficients in
D-arrows. This also works symmetrically monoidally.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Free
open Cat SMC SMC.Obj

class Preadd (C : SMC) where
  [group (X Y : C.Obj) : AddCommGroup (X ⟶ˢ Y)]
  add_comp {X Y Z : C.Obj} (g g' : Y ⟶ˢ Z) (f : X ⟶ˢ Y) :
    (g + g') ∘ˢ f = g ∘ˢ f + g' ∘ˢ f
  comp_add {X Y Z : C.Obj} (g : Y ⟶ˢ Z) (f f' : X ⟶ˢ Y) :
    g ∘ˢ (f + f') = g ∘ˢ f + g ∘ˢ f'

attribute [implicit_reducible] Preadd.group
attribute [scoped instance] Preadd.group

class Biadd (C : SMC) [Preadd C] [C.Tensor] : Prop where
  add_tens {X X' Y Y' : C.Obj} (f f' : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (f + f') ⊗ʰ g = f ⊗ʰ g + f' ⊗ʰ g
  tens_add {X X' Y Y' : C.Obj} (f : X ⟶ˢ X') (g g' : Y ⟶ˢ Y') :
    f ⊗ʰ (g + g') = f ⊗ʰ g + f ⊗ʰ g'

section
open ShaFiniteness ShaFiniteness.Stage

instance {C : Stage} : Preadd C.smc where
  group X Y := inferInstanceAs (AddCommGroup (X ⟶ₒ Y))
  add_comp _ _ _ := rfl
  comp_add {X Y Z} g f f' := by
    let g' : Y ⟶ₒ Z := g
    exact Stage.Obj.Hom.ext (fun _ => map_add g' _ _)

instance {C : Stage} [C.Tensor] : Biadd C.smc where
  add_tens := Stage.Tensor.add_map
  tens_add := Stage.Tensor.map_add

end

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {ι κ : Type*} (f : ι → A → κ → B → C)
  (h₁ : ∀ i x x' j y, f i (x + x') j y = f i x j y + f i x' j y)
  (h₂ : ∀ i x j y y', f i x j (y + y') = f i x j y + f i x j y')

include h₁ h₂ in
def bilift : (ι →₀ A) →+ (κ →₀ B) →+ C :=
  Finsupp.liftAddHom fun i =>
    AddMonoidHom.mk'
      (fun x => Finsupp.liftAddHom (fun j => AddMonoidHom.mk' (f i x j) (h₂ i x j)))
      (fun x x' => by rw [← map_add]; congr 1; funext j; exact DFunLike.ext _ _ (h₁ i x x' j))

theorem bilift_single (i x j y) :
    bilift f h₁ h₂ (Finsupp.single i x) (Finsupp.single j y) = f i x j y := by
  rw [bilift, Finsupp.liftAddHom_apply_single]
  exact Finsupp.liftAddHom_apply_single _ _ _

end

variable {C : SMC} {D : SMC} [Preadd D]
  {W X Y Z : (C.prod D).Obj}

namespace Lin

@[implicit_reducible] def Arrow (X Y : (C.prod D).Obj) :=
  (X.1 ⟶ˢ Y.1) →₀ (X.2 ⟶ˢ Y.2)

instance : AddCommGroup (Arrow X Y) := by unfold Arrow; infer_instance

def basis (f : X ⟶ˢ Y) : Arrow X Y := Finsupp.single f.1 f.2

@[elab_as_elim] theorem induction {P : Arrow X Y → Prop} (u : Arrow X Y)
    (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (basis : ∀ f, P (basis f)) : P u :=
  Finsupp.induction_linear u zero add fun f g => basis (f, g)

def compHom : Arrow Y Z →+ Arrow X Y →+ Arrow X Z :=
  bilift
    (fun g v f u => Finsupp.single (g ∘ˢ f) (v ∘ˢ u))
    (by intros; rw [Preadd.add_comp, Finsupp.single_add])
    (by intros; rw [Preadd.comp_add, Finsupp.single_add])

def comp (g : Arrow Y Z) (f : Arrow X Y) : Arrow X Z := compHom g f

@[simp] theorem zero_comp (f : Arrow X Y) :
    comp (0 : Arrow Y Z) f = 0 := by rw [comp, map_zero]; rfl
@[simp] theorem comp_zero (g : Arrow Y Z) :
    comp g (0 : Arrow X Y) = 0 := map_zero (compHom g)
@[local simp] theorem add_comp (g g' : Arrow Y Z) (f : Arrow X Y) :
    comp (g + g') f = comp g f + comp g' f := DFunLike.congr_fun (map_add compHom g g') f
@[local simp] theorem comp_add (g : Arrow Y Z) (f f' : Arrow X Y) :
    comp g (f + f') = comp g f + comp g f' := map_add (compHom g) f f'

theorem basis_comp (g : Y ⟶ˢ Z) (f : X ⟶ˢ Y) :
    comp (basis g) (basis f) = basis (g ∘ˢ f) :=
  bilift_single _ _ _ g.1 g.2 f.1 f.2

theorem assoc (h : Arrow Y Z) (g : Arrow X Y) (f : Arrow W X) :
    comp (comp h g) f = comp h (comp g f) := by
  induction h using induction
  · simp
  · simp [*]
  induction g using induction
  · simp
  · simp [*]
  induction f using induction
  · simp
  · simp [*]
  · simp [basis_comp]

end Lin

attribute [local simp] Lin.add_comp Lin.comp_add

variable (C D) in
@[implicit_reducible] def Lin : SMC where
  Obj := (C.prod D).Obj
  Hom' := Lin.Arrow
  id' X := Lin.basis X.id
  comp' g f := Lin.comp g f
  id_comp' f := by induction f using Lin.induction <;> simp [Lin.basis_comp, *]
  comp_id' f := by induction f using Lin.induction <;> simp [Lin.basis_comp, *]
  assoc' := Lin.assoc

namespace Lin

instance : Preadd (Lin C D) where
  group X Y := inferInstanceAs (AddCommGroup (Arrow X Y))
  add_comp := add_comp
  comp_add := comp_add

def incl (C D : SMC) [Preadd D] : Fun (C.prod D) (Lin C D) where
  obj X := X
  map := basis
  map_id _ := rfl
  map_comp g f := (basis_comp g f).symm

theorem incl_add (f : X.1 ⟶ˢ Y.1) (u v : X.2 ⟶ˢ Y.2) :
    (incl C D).map (X := X) (Y := Y) (f, u + v) =
      (incl C D).map (f,u) + (incl C D).map (f,v) :=
  Finsupp.single_add _ _ _

section Tensor

variable [C.Tensor] [D.Tensor] [Biadd D]
  {X' Y' Z' : (C.prod D).Obj}

def tensHom : Arrow X Y →+ Arrow X' Y' →+ Arrow (X ⊗ˢ X') (Y ⊗ˢ Y') :=
  bilift
    (fun f u g v => Finsupp.single (f ⊗ʰ g) (u ⊗ʰ v))
    (by intros; rw [Biadd.add_tens, Finsupp.single_add])
    (by intros; rw [Biadd.tens_add, Finsupp.single_add])

def tens (g : Arrow X Y) (f : Arrow X' Y') : Arrow (X ⊗ˢ X') (Y ⊗ˢ Y') := tensHom g f

@[simp] theorem zero_tens (f : Arrow X' Y') :
    tens (0 : Arrow X Y) f = 0 := by rw [tens, map_zero]; rfl
@[simp] theorem tens_zero (g : Arrow X Y) :
    tens g (0 : Arrow X' Y') = 0 := map_zero (tensHom g)
@[local simp] theorem add_tens (g g' : Arrow X Y) (f : Arrow X' Y') :
    tens (g + g') f = tens g f + tens g' f := DFunLike.congr_fun (map_add tensHom g g') f
@[local simp] theorem tens_add (g : Arrow X Y) (f f' : Arrow X' Y') :
    tens g (f + f') = tens g f + tens g f' := map_add (tensHom g) f f'

theorem basis_tens (f : X ⟶ˢ Y) (g : X' ⟶ˢ Y') :
    tens (basis f) (basis g) = basis (f ⊗ʰ g) :=
  bilift_single _ _ _ f.1 f.2 g.1 g.2

theorem tens_comp (g : Arrow Y Z) (f : Arrow X Y) (g' : Arrow Y' Z') (f' : Arrow X' Y') :
    tens (comp g f) (comp g' f') = comp (tens g g') (tens f f') := by
  induction g using induction
  · simp
  · simp [*]
  induction f using induction
  · simp
  · simp [*]
  induction g' using induction
  · simp
  · simp [*]
  induction f' using induction
  · simp
  · simp [*]
  · rw [basis_comp, basis_comp, basis_tens, basis_tens, basis_tens, basis_comp, Hom.tens_comp]

theorem assoc_nat (f : Arrow X X') (g : Arrow Y Y') (h : Arrow Z Z') :
    comp (basis (X'.assoc Y' Z').hom) (tens (tens f g) h) =
      comp (tens f (tens g h)) (basis (X.assoc Y Z).hom) := by
  induction f using induction
  · simp
  · simp [*]
  induction g using induction
  · simp
  · simp [*]
  induction h using induction
  · simp
  · simp [*]
  · simp only [basis_tens, basis_comp, Obj.assoc_nat]

theorem braid_nat (f : Arrow X X') (g : Arrow Y Y') :
    comp (basis (X'.braid Y').hom) (tens f g) =
      comp (tens g f) (basis (X.braid Y).hom) := by
  induction f using induction
  · simp
  · simp [*]
  induction g using induction
  · simp
  · simp [*]
  · simp only [basis_tens, basis_comp, Obj.braid_nat]

theorem unitLeft_nat (f : Arrow X X') :
    comp (basis X'.unitLeft.hom) (tens (basis (C.prod D).unit.id) f) =
      comp f (basis X.unitLeft.hom) := by
  induction f using induction
  · simp
  · simp [*]
  · simp only [basis_tens, basis_comp, Obj.unitLeft_nat]

theorem unitRight_nat (f : Arrow X X') :
    comp (basis X'.unitRight.hom) (tens f (basis (C.prod D).unit.id)) =
      comp f (basis X.unitRight.hom) := by
  induction f using induction
  · simp
  · simp [*]
  · simp only [basis_tens, basis_comp, Obj.unitRight_nat]

variable (W X Y Z)

theorem pentagon :
    comp (tens (basis W.id) (basis (X.assoc Y Z).hom))
      (comp (basis (W.assoc (X ⊗ˢ Y) Z).hom)
        (tens (basis (W.assoc X Y).hom) (basis Z.id))) =
      comp (basis (W.assoc X (Y ⊗ˢ Z)).hom)
        (basis ((W ⊗ˢ X).assoc Y Z).hom) := by
  simp only [basis_tens, basis_comp]
  exact congrArg basis (Tensor.pentagon ..)

theorem triangle :
    comp (tens (basis X.id) (basis Y.unitLeft.hom)) (basis (X.assoc _ Y).hom) =
      tens (basis X.unitRight.hom) (basis Y.id) := by
  simp only [basis_tens, basis_comp]
  exact congrArg basis (Tensor.triangle ..)

theorem hexagon :
    comp (basis (Y.assoc Z X).hom)
      (comp (basis (X.braid (Y ⊗ˢ Z)).hom) (basis (X.assoc Y Z).hom)) =
      comp (tens (basis Y.id) (basis (X.braid Z).hom))
        (comp (basis (Y.assoc X Z).hom) (tens (basis (X.braid Y).hom) (basis Z.id))) := by
  simp only [basis_tens, basis_comp]
  exact congrArg basis (Tensor.hexagon ..)

def basisIso {X Y : (C.prod D).Obj} (e : X ≅ˢ Y) : Iso (C := Lin C D) X Y where
  hom := basis e.hom
  inv := basis e.inv
  inv_hom := (basis_comp e.inv e.hom).trans (congrArg basis e.inv_hom)
  hom_inv := (basis_comp e.hom e.inv).trans (congrArg basis e.hom_inv)

instance : (Lin C D).Tensor where
  obj := Obj.tens (C := C.prod D)
  unit := (C.prod D).unit
  map f g := tens f g
  assoc _ _ _ := basisIso (Obj.assoc ..)
  braid _ _ := basisIso (Obj.braid ..)
  unitLeft _ := basisIso (Obj.unitLeft _)
  unitRight _ := basisIso (Obj.unitRight _)
  map_id X Y :=
    (basis_tens (Obj.id (C := C.prod D) X) (Obj.id (C := C.prod D) Y)).trans
      (congrArg basis (id_tens_id ..))
  map_comp := tens_comp
  assoc_nat := assoc_nat
  braid_nat := braid_nat
  unitLeft_nat := unitLeft_nat
  unitRight_nat := unitRight_nat
  pentagon W X Y Z := pentagon W X Y Z
  triangle X Y := triangle X Y
  symmetry X Y :=
    (basis_comp (Obj.braid (C := C.prod D) Y X).hom (Obj.braid (C := C.prod D) X Y).hom).trans
      (congrArg basis (Tensor.symmetry ..))
  hexagon X Y Z := hexagon X Y Z

instance : Biadd (Lin C D) where
  add_tens := add_tens
  tens_add := tens_add

variable {X Y}

theorem incl_tens (f : X ⟶ˢ Y) (g : X' ⟶ˢ Y') :
    (incl C D).map (f ⊗ʰ g) = (incl C D).map f ⊗ʰ (incl C D).map g :=
  (basis_tens f g).symm

theorem incl_assoc (X Y Z : (C.prod D).Obj) :
    (incl C D).map (X.assoc Y Z).hom =
    (((incl C D).obj X).assoc ((incl C D).obj Y) ((incl C D).obj Z)).hom := rfl

instance : (incl C D).Monoidal where
  tens _ _ := Iso.refl _
  unit := Iso.refl _
  naturality := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Hom.id_comp, Hom.comp_id, incl_tens]
  assoc := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, Iso.refl_hom,
      id_tens_id, id_tens_id, Hom.id_comp, Hom.id_comp, Hom.comp_id,
      Hom.comp_id, incl_assoc]
  braid := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Hom.id_comp, Hom.comp_id]
    rfl
  unitLeft := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, id_tens_id, Hom.comp_id, Hom.comp_id]
    rfl
  unitRight := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, id_tens_id, Hom.comp_id, Hom.comp_id]
    rfl

end Tensor
end Lin

namespace Preadd

/-- An additive functor. -/
structure LinFun (C D : SMC) [Preadd C] [Preadd D] extends Fun C D where
  map_add {X Y : C.Obj} (f g : X ⟶ˢ Y) : map (f + g) = map f + map g

variable {U V T : D.Obj}

def post (g : V ⟶ˢ T) : (U ⟶ˢ V) →+ (U ⟶ˢ T) :=
  AddMonoidHom.mk' (g ∘ˢ ·) (comp_add g)

def pre (f : U ⟶ˢ V) : (V ⟶ˢ T) →+ (U ⟶ˢ T) :=
  AddMonoidHom.mk' (· ∘ˢ f) (fun _ _ => add_comp ..)

@[simp] theorem zero_comp (f : U ⟶ˢ V) : (0 : V ⟶ˢ T) ∘ˢ f = 0 := map_zero (pre f)
@[simp] theorem comp_zero (g : V ⟶ˢ T) : g ∘ˢ (0 : U ⟶ˢ V) = 0 := map_zero (post g)

variable {ι : Type*} [Fintype ι]

theorem sum_comp (g : ι → (V ⟶ˢ T)) (f : U ⟶ˢ V) :
    (∑ i, g i) ∘ˢ f = ∑ i, g i ∘ˢ f := map_sum (pre f) _ _

theorem comp_sum (g : V ⟶ˢ T) (f : ι → (U ⟶ˢ V)) :
    g ∘ˢ (∑ i, f i) = ∑ i, g ∘ˢ f i := map_sum (post g) _ _

namespace LinFun
variable [Preadd C] (F : LinFun D C)

def mapHom : (U ⟶ˢ V) →+ (F.obj U ⟶ˢ F.obj V) :=
  AddMonoidHom.mk' F.map F.map_add

@[simp] theorem map_zero : F.map (0 : U ⟶ˢ V) = 0 := _root_.map_zero F.mapHom

theorem map_sum (f : ι → (U ⟶ˢ V)) :
    F.map (∑ i, f i) = ∑ i, F.map (f i) := _root_.map_sum F.mapHom _ _

end LinFun
end Preadd

namespace Lin
open Preadd

variable {E : SMC} [Preadd E]

/-- Right-additive functor on the product. -/
structure Rep (C D E : SMC) [Preadd D] [Preadd E] extends Fun (C.prod D) E where
  map_add {X Y : (C.prod D).Obj} (f : X.1 ⟶ˢ Y.1) (u v : X.2 ⟶ˢ Y.2) :
    map (X := X) (Y := Y) (f, u + v) = map (f,u) + map (f,v)

variable (F : Rep C D E)

def eval : Arrow X Y →+ (F.obj X ⟶ˢ F.obj Y) :=
  Finsupp.liftAddHom (fun f => AddMonoidHom.mk' (fun u => F.map (f,u)) (F.map_add f))

theorem eval_basis (f : X ⟶ˢ Y) : eval F (basis f) = F.map f :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem eval_comp (g : Arrow Y Z) (f : Arrow X Y) :
    eval F (comp g f) = eval F g ∘ˢ eval F f := by
  induction g using induction
  · simp
  · simp [Preadd.add_comp, *]
  induction f using induction
  · simp
  · simp [Preadd.comp_add, *]
  · rw [basis_comp, eval_basis, eval_basis, eval_basis, F.map_comp]

@[implicit_reducible] def extend : LinFun (Lin C D) E where
  obj := F.obj
  map := eval F
  map_id X := (eval_basis F (Obj.id (C := C.prod D) X)).trans (F.map_id X)
  map_comp := eval_comp F
  map_add {X Y} f g := (eval F (X := X) (Y := Y)).map_add f g

theorem extend_map (f : X ⟶ˢ Y) :
    (extend F).map ((incl C D).map f) = F.map f :=
  eval_basis F _

@[elab_as_elim] theorem hom_induction {P : ((incl C D).obj X ⟶ˢ (incl C D).obj Y) → Prop}
    (u : (incl C D).obj X ⟶ˢ (incl C D).obj Y)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v)) (basis : ∀ f, P ((incl C D).map f)) :
    P u :=
  induction u zero add basis

end Lin
end OAI.NumberTheory.BSD.Transfer.Free
