module

public import OAI.NumberTheory.BSD.Cat.FiberKit
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Tensor concrete substages

Inherit a tensor structure on a substage built with `FiberKit`. The
forgetful functor commutes with all finite tensor products on objects
definitionally.

* `FiberKit.Binary`: minimal data to inherit a tensor structure
* `FiberKit.Tensor`: with chosen marks for n-ary tensors. The default
  choice is given by `Binary.extend`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.FiberKit

open Obj BSD.Cat

variable {G : Stage} [G.Tensor]

structure Binary (K : FiberKit G) where
  munit : K.Mark G.unit
  mtens {X Y} (x : K.Mark X) (y : K.Mark Y) : K.Mark (X ⊗ₒ Y)
  wtens {X X' Y Y'} {x : K.Mark X} {x' : K.Mark X'} {y : K.Mark Y} {y' : K.Mark Y'}
    {f g} : f ∈ K.wire x x' → g ∈ K.wire y y' →
    f ⊗ₕ g ∈ K.wire (mtens x y) (mtens x' y')
  wassoc {X Y Z} (x : K.Mark X) (y : K.Mark Y) (z : K.Mark Z) :
    (assoc X Y Z).hom ∈ K.wire (mtens (mtens x y) z) (mtens x (mtens y z))
  wbraid {X Y} (x : K.Mark X) (y : K.Mark Y) :
    (braid X Y).hom ∈ K.wire (mtens x y) (mtens y x)
  wunitLeft {X} (x : K.Mark X) : X.unitLeft.hom ∈ K.wire (mtens munit x) x
  wunitRight {X} (x : K.Mark X) : X.unitRight.hom ∈ K.wire (mtens x munit) x

variable {K : FiberKit G}

namespace Binary

variable (B : K.Binary)

@[implicit_reducible] def mfold : {n : ℕ} → {X : Fin n → G.Obj} → (∀ i, K.Mark (X i)) → K.Mark (fold X)
  | 0, _, _ => B.munit
  | _+1, _, x => B.mtens (x 0) (mfold fun i => x i.succ)

@[implicit_reducible] def obj (X Y : K.stage.Obj) : K.stage.Obj :=
  K.obj (B.mtens (K.mark X) (K.mark Y))

@[implicit_reducible] def unit : K.stage.Obj :=
  K.obj B.munit

@[implicit_reducible] def foldObj {n : ℕ} (X : Fin n → K.stage.Obj) : K.stage.Obj :=
  packFold B.obj B.unit X

-- Written in the same form as AddFun.foldIso
def cmp : {n : ℕ} → (X : Fin n → K.stage.Obj) →
    (K.forget.obj (B.foldObj X) ≅ₒ fold fun i => K.forget.obj (X i))
  | 0, _ => Iso.refl _
  | _+1, X =>
    (Iso.refl _).trans
      ((Iso.refl (K.forget.obj (X 0))).tens (cmp fun i => X i.succ))

theorem wcmp {n : ℕ} (X : Fin n → K.stage.Obj) :
    (B.cmp X).hom ∈ K.wire (K.mark (B.foldObj X)) (B.mfold fun i => K.mark (X i)) := by
  induction n with
  | zero => exact K.wid B.munit
  | succ n ih =>
    exact B.wtens (K.wid (K.mark (X 0))) (ih fun i => X i.succ)

end Binary

class Tensor (K : FiberKit G) extends K.Binary where
  mpack {n : ℕ} {X : Fin n → G.Obj} (x : ∀ i, K.Mark (X i)) : K.Mark (pack X)
  wpack {n : ℕ} {X : Fin n → G.Obj} (x : ∀ i, K.Mark (X i)) :
    (packFoldIso X).hom ∈ K.wire (toBinary.mfold x) (mpack x)

@[implicit_reducible] def Binary.extend (B : K.Binary) : K.Tensor where
  toBinary := B
  mpack x := K.mt (B.mfold x) (packFoldIso _)
  wpack x := K.wtrans (B.mfold x) (packFoldIso _)

variable [T : K.Tensor]

instance instTensor : K.stage.Tensor where
  obj := T.toBinary.obj
  unit := T.toBinary.unit
  map f g :=
    K.liftHom _ _ _ (T.wtens (K.wire_map f) (K.wire_map g))
  assoc X Y Z :=
    K.liftIso _ _ (assoc ..) (T.wassoc (K.mark X) (K.mark Y) (K.mark Z))
  braid X Y :=
    K.liftIso _ _ (braid ..) (T.wbraid (K.mark X) (K.mark Y))
  unitLeft X := K.liftIso _ _ (unitLeft _) (T.wunitLeft (K.mark X))
  unitRight X := K.liftIso _ _ (unitRight _) (T.wunitRight (K.mark X))
  map_id X Y :=
    K.forget.injective_map (id_tens_id (K.forget.obj X) (K.forget.obj Y))
  map_comp f' f g' g := K.forget.injective_map
    (Hom.tens_comp (K.forget.map f') (K.forget.map f) (K.forget.map g') (K.forget.map g))
  add_map f f' g := K.forget.injective_map
    (Hom.add_tens (K.forget.map f) (K.forget.map f') (K.forget.map g))
  map_add f g g' := K.forget.injective_map
    (Hom.tens_add (K.forget.map f) (K.forget.map g) (K.forget.map g'))
  assoc_nat f g h := K.forget.injective_map
    (assoc_nat (K.forget.map f) (K.forget.map g) (K.forget.map h))
  braid_nat f g := K.forget.injective_map
    (braid_nat (K.forget.map f) (K.forget.map g))
  unitLeft_nat f := K.forget.injective_map (unitLeft_nat (K.forget.map f))
  unitRight_nat f := K.forget.injective_map (unitRight_nat (K.forget.map f))
  pentagon W X Y Z := K.forget.injective_map
    (Tensor.pentagon (K.forget.obj W) (K.forget.obj X) (K.forget.obj Y) (K.forget.obj Z))
  triangle X Y := K.forget.injective_map (Tensor.triangle (K.forget.obj X) (K.forget.obj Y))
  symmetry X Y := K.forget.injective_map (Tensor.symmetry (K.forget.obj X) (K.forget.obj Y))
  hexagon X Y Z := K.forget.injective_map
    (Tensor.hexagon (K.forget.obj X) (K.forget.obj Y) (K.forget.obj Z))
  rexact X _ _ _ _ _ h := by
    have e := Tensor.rexact (K.forget.obj X) (K.forget.map_rexact h)
    exact ⟨K.cut_injective e.1, e.2⟩
  packData X :=
    ⟨K.obj (T.mpack fun i => K.mark (X i)),
     K.liftIso _ _ ((T.toBinary.cmp X).trans (packFoldIso _))
       (K.wcomp (T.wpack fun i => K.mark (X i)) (T.toBinary.wcmp X))⟩

instance [G.TensorVol] : K.stage.TensorVol where
  vol_unit := TensorVol.vol_unit (C := G)
  vol_tens X Y := TensorVol.vol_tens (K.forget.obj X) (K.forget.obj Y)

instance [G.TensorFlat] : K.stage.TensorFlat where
  flat X := {
    toRExact := inferInstance
    map_lexact h := by
      have e := (K.forget.obj X).tensLeft.map_lexact (K.forget.map_lexact h)
      exact ⟨e.1, K.cut_injective e.2⟩ }

instance : K.forget.Monoidal where
  tens X Y := Iso.refl _
  unit := Iso.refl _
  naturality _ _ := rfl
  assoc X Y Z := by
    change ((K.forget.obj X).id ⊗ₕ (K.forget.obj Y ⊗ₒ K.forget.obj Z).id) ∘ₒ _ =
      _ ∘ₒ ((K.forget.obj X ⊗ₒ K.forget.obj Y).id ⊗ₕ (K.forget.obj Z).id) ∘ₒ _
    rw [id_tens_id, id_tens_id]
    rfl
  braid _ _ := rfl
  unitLeft X := by
    change _ = _ ∘ₒ (G.unit.id ⊗ₕ (K.forget.obj X).id) ∘ₒ _
    rw [id_tens_id]
    rfl
  unitRight X := by
    change _ = _ ∘ₒ ((K.forget.obj X).id ⊗ₕ G.unit.id) ∘ₒ _
    rw [id_tens_id]
    rfl

variable (K)

theorem forget_foldIso {n : ℕ} (X : Fin n → K.stage.Obj) :
    K.forget.foldIso X = T.toBinary.cmp X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AddFun.foldIso, Binary.cmp, ih]
    rfl

theorem forget_packIso {n : ℕ} (X : Fin n → K.stage.Obj) :
    K.forget.packIso X = Iso.refl _ := by
  rw [AddFun.packIso, K.forget_foldIso]
  ext x
  exact (packFoldIso X).apply_symm_apply x

theorem forget_tensorIso {ι : Type*} [Finite ι] (X : ι → K.stage.Obj) :
    K.forget.tensorIso X = Iso.refl _ :=
  K.forget_packIso _

end OAI.NumberTheory.ShaFiniteness.Stage.FiberKit
