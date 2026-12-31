module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Tensor products on additive categories

We use the customary finite signature (associator, braiding, unitors; pentagon,
hexagon, symmetry, triangle). Light on imports, to accompany `Ac`.

* `SemTensor C` : symmetric semimonoidal additive category (no unit)
* `Tensor C` : symmetric monoidal additive category
* `STFun C D` : symmetric semimonoidal additive functors
* `TFun C D` : symmetric monoidal additive functors
* `tLeft X` : `X ⊗ₒ (-)`; `tRight Y` : `(-) ⊗ₒ Y`; as additive functors.

Open `scoped OAI.NumberTheory.Langlands.Ac`:

* `X ⊗ₒ Y` objects; `f ⊗ₐ g` arrows; tensoring arrows is the primitive operation
* `X ◁ₐ g`, `f ▷ₐ Y` whiskering, notation for tensoring by identity morphisms

Both bind tighter than composition. Parenthesize for mixed tensor/whiskering
expressions.

See `OAI.NumberTheory.Langlands.TensorFunctorComposition` for composing monoidal functors. Higher
coherence,
cylinder operations and rectangle interchange for predicates are in other files.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

/-- A symmetric semimonoidal (= nonunital monoidal) category structure on an additive
category. -/
class SemTensor (C : Ac.{u}) where
  /-- Tensor product of objects. -/
  tObj : C → C → C
  /-- Tensor product of arrows. -/
  tMap : ∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (tObj X Y) (tObj X' Y')
  tMap_aid : ∀ X Y, tMap (aid X) (aid Y) = aid (tObj X Y)
  tMap_seq : ∀ {X X' X'' Y Y' Y''} (f : Mor X X') (f' : Mor X' X'')
      (g : Mor Y Y') (g' : Mor Y' Y''),
    tMap (f ≫ₐ f') (g ≫ₐ g') = tMap f g ≫ₐ tMap f' g'
  add_tMap : ∀ {X X' Y Y'} (f f' : Mor X X') (g : Mor Y Y'),
    tMap (f + f') g = tMap f g + tMap f' g
  tMap_add : ∀ {X X' Y Y'} (f : Mor X X') (g g' : Mor Y Y'),
    tMap f (g + g') = tMap f g + tMap f g'
  /-- Associator. -/
  tAssoc : ∀ X Y Z, IsoA (tObj (tObj X Y) Z) (tObj X (tObj Y Z))
  tAssoc_nat : ∀ {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z'),
    tMap (tMap f g) h ≫ₐ (tAssoc _ _ _).hom = (tAssoc _ _ _).hom ≫ₐ tMap f (tMap g h)
  tPentagon : ∀ W X Y Z,
    tMap (tAssoc W X Y).hom (aid Z) ≫ₐ (tAssoc W (tObj X Y) Z).hom ≫ₐ
      tMap (aid W) (tAssoc X Y Z).hom =
    (tAssoc (tObj W X) Y Z).hom ≫ₐ (tAssoc W X (tObj Y Z)).hom
  /-- Symmetry. -/
  tBraid : ∀ X Y, IsoA (tObj X Y) (tObj Y X)
  tBraid_nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    tMap f g ≫ₐ (tBraid _ _).hom = (tBraid _ _).hom ≫ₐ tMap g f
  tSymmetry : ∀ X Y, (tBraid X Y).hom ≫ₐ (tBraid Y X).hom = aid _
  tHexagon : ∀ X Y Z,
    (tAssoc X Y Z).hom ≫ₐ (tBraid X (tObj Y Z)).hom ≫ₐ (tAssoc Y Z X).hom =
    tMap (tBraid X Y).hom (aid Z) ≫ₐ (tAssoc Y X Z).hom ≫ₐ tMap (aid Y) (tBraid X Z).hom

export SemTensor (tObj tMap tAssoc tBraid
  tMap_aid tMap_seq add_tMap tMap_add tAssoc_nat tBraid_nat tPentagon tSymmetry tHexagon)

namespace Ac

scoped infixr:85 " ⊗ₒ " => SemTensor.tObj
scoped infixr:85 " ⊗ₐ " => SemTensor.tMap
scoped notation:86 X:87 " ◁ₐ " g:86 => SemTensor.tMap (OAI.NumberTheory.Langlands.aid X) g
scoped notation:86 f:86 " ▷ₐ " Y:87 => SemTensor.tMap f (OAI.NumberTheory.Langlands.aid Y)

end Ac

/-- A symmetric monoidal category structure on an additive category. -/
class Tensor (C : Ac.{u}) extends SemTensor C where
  /-- Tensor unit. -/
  tUnit : C
  /-- Left unitor. -/
  tLUnit : ∀ X, IsoA (tUnit ⊗ₒ X) X
  /-- Right unitor. -/
  tRUnit : ∀ X, IsoA (X ⊗ₒ tUnit) X
  tLUnit_nat : ∀ {X X'} (f : Mor X X'), tUnit ◁ₐ f ≫ₐ (tLUnit X').hom = (tLUnit X).hom ≫ₐ f
  tRUnit_nat : ∀ {X X'} (f : Mor X X'), f ▷ₐ tUnit ≫ₐ (tRUnit X').hom = (tRUnit X).hom ≫ₐ f
  tTriangle : ∀ X Y,
    (tAssoc X tUnit Y).hom ≫ₐ X ◁ₐ (tLUnit Y).hom = (tRUnit X).hom ▷ₐ Y

abbrev tUnit (C : Ac) [Tensor C] : C := Tensor.tUnit

export Tensor (tLUnit tRUnit tLUnit_nat tRUnit_nat tTriangle)

/-- Strong symmetric semimonoidal additive functor. -/
structure STFun (C : Ac.{u}) (D : Ac.{v}) [SemTensor C] [SemTensor D] extends AF C D where
  mul : ∀ X Y, IsoA (obj X ⊗ₒ obj Y) (obj (X ⊗ₒ Y))
  mul_nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    map f ⊗ₐ map g ≫ₐ (mul _ _).hom = (mul _ _).hom ≫ₐ map (f ⊗ₐ g)
  assoc : ∀ X Y Z,
    (mul X Y).hom ▷ₐ obj Z ≫ₐ (mul _ _).hom ≫ₐ map (tAssoc X Y Z).hom =
    (tAssoc (obj X) (obj Y) (obj Z)).hom ≫ₐ obj X ◁ₐ (mul Y Z).hom ≫ₐ (mul _ _).hom
  braid : ∀ X Y,
    (mul X Y).hom ≫ₐ map (tBraid X Y).hom = (tBraid _ _).hom ≫ₐ (mul Y X).hom

/-- Strong symmetric monoidal additive functor. -/
structure TFun (C : Ac.{u}) (D : Ac.{v}) [Tensor C] [Tensor D] extends STFun C D where
  unit : IsoA (tUnit D) (obj (tUnit C))
  lunit : ∀ X,
    unit.hom ▷ₐ obj X ≫ₐ (mul _ _).hom ≫ₐ map (tLUnit X).hom = (tLUnit (obj X)).hom
  runit : ∀ X,
    obj X ◁ₐ unit.hom ≫ₐ (mul _ _).hom ≫ₐ map (tRUnit X).hom = (tRUnit (obj X)).hom

variable {C D : Ac}

instance [SemTensor C] [SemTensor D] : Coe (STFun C D) (AF C D) := ⟨STFun.toAF⟩
instance [Tensor C] [Tensor D] : Coe (TFun C D) (STFun C D) := ⟨TFun.toSTFun⟩
instance [SemTensor C] [SemTensor D] : CoeFun (STFun C D) (fun _ => C → D) := ⟨fun F => F.obj⟩
instance [Tensor C] [Tensor D] : CoeFun (TFun C D) (fun _ => C → D) := ⟨fun F => F.obj⟩

variable [SemTensor C] {X X' X'' Y Y' Y'' : C}

attribute [simp] tMap_aid tSymmetry

theorem tMap_seq_tMap (f : Mor X X') (g : Mor Y Y') (f' : Mor X' X'') (g' : Mor Y' Y'') :
    f ⊗ₐ g ≫ₐ f' ⊗ₐ g' = (f ≫ₐ f') ⊗ₐ (g ≫ₐ g') :=
  (tMap_seq _ _ _ _).symm

theorem wl_seq (X : C) (g : Mor Y Y') (g' : Mor Y' Y'') :
    X ◁ₐ (g ≫ₐ g') = X ◁ₐ g ≫ₐ X ◁ₐ g' := by
  rw [tMap_seq_tMap, Mor.aid_seq]

theorem wr_seq (f : Mor X X') (f' : Mor X' X'') (Y : C) :
    (f ≫ₐ f') ▷ₐ Y = f ▷ₐ Y ≫ₐ f' ▷ₐ Y := by
  rw [tMap_seq_tMap, Mor.aid_seq]

theorem wl_seq_wr (f : Mor X X') (g : Mor Y Y') : X ◁ₐ g ≫ₐ f ▷ₐ Y' = f ⊗ₐ g := by
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

theorem wr_seq_wl (f : Mor X X') (g : Mor Y Y') : f ▷ₐ Y ≫ₐ X' ◁ₐ g = f ⊗ₐ g := by
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

/-- Tensoring on the left. -/
@[instance_reducible] def tLeft (X : C) : AF C C where
  obj Y := X ⊗ₒ Y
  map g := X ◁ₐ g
  map_aid := tMap_aid X
  map_seq := wl_seq X
  map_add := tMap_add _

/-- Tensoring on the right. -/
@[instance_reducible] def tRight (Y : C) : AF C C where
  obj X := X ⊗ₒ Y
  map f := f ▷ₐ Y
  map_aid _ := tMap_aid _ _
  map_seq f f' := wr_seq f f' _
  map_add f f' := add_tMap f f' _

def IsoA.tensor (f : IsoA X X') (g : IsoA Y Y') : IsoA (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  ⟨f.hom ⊗ₐ g.hom, f.inv ⊗ₐ g.inv, by simp [tMap_seq_tMap], by simp [tMap_seq_tMap]⟩

end OAI.NumberTheory.Langlands
