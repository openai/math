module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Clock frame

A symmetric monoidal realization of pure wires and their matrices,
as in Paper 1 "Wires". Rank and charge conditions separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Filter

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K]

open scoped Classical in
def moveMatrix {α β : Type*} (f : α → β) : Matrix β α ℚ :=
  Matrix.of fun b a ↦ if b = f a then 1 else 0

namespace PureWire

abbrev Mat (X Y : PureWire c) :=
  (i : I) → Matrix (Y.idx i) (X.idx i) ℚ

def idMat (X : PureWire c) : Mat X X := fun _ ↦ moveMatrix id

def Mat.seq {X Y Z : PureWire c} (f : Mat X Y) (g : Mat Y Z) : Mat X Z :=
  fun i ↦ letI := Fintype.ofFinite (Y.idx i); g i * f i

def Mat.tensor {X X' Y Y' : PureWire c} (f : Mat X X') (g : Mat Y Y') :
    Mat (X.tensor Y) (X'.tensor Y') :=
  fun i ↦ Matrix.kronecker (f i) (g i)

end PureWire

/-- Realization data. Off-energy matrices taken to zero. -/
structure Frame (c : Clock I) (K : Ac) [Tensor K] where
  obj : PureWire c → K
  map : ∀ X Y, X.Mat Y → Mor (obj X) (obj Y)
  mul : ∀ X Y, IsoA (obj X ⊗ₒ obj Y) (obj (X.tensor Y))
  unit : IsoA (tUnit K) (obj c.unit)

namespace Frame

instance : CoeFun (Frame c K) (fun _ ↦ PureWire c → K) := ⟨obj⟩

variable (F : Frame c K)

def move (X Y : PureWire c) (f : (i : I) → X.idx i → Y.idx i) : Mor (F X) (F Y) :=
  F.map X Y fun i ↦ moveMatrix (f i)

structure Law : Prop where
  map_congr {X Y : PureWire c} {f g : X.Mat Y} :
    (∀ᶠ i in c.U.f, f i = g i) → F.map X Y f = F.map X Y g
  map_off {X Y : PureWire c} (h : ¬X.Matches Y) (f : X.Mat Y) : F.map X Y f = 0
  map_id (X : PureWire c) : F.map X X X.idMat = aid _
  map_seq {X Y Z : PureWire c} (h : X.Matches Y) (k : Y.Matches Z)
      (f : X.Mat Y) (g : Y.Mat Z) :
    F.map X Z (f.seq g) = F.map X Y f ≫ₐ F.map Y Z g
  map_add {X Y : PureWire c} (f g : X.Mat Y) :
    F.map X Y (f + g) = F.map X Y f + F.map X Y g
  mul_nat {X X' Y Y' : PureWire c} (h : X.Matches X') (k : Y.Matches Y')
      (f : X.Mat X') (g : Y.Mat Y') :
    F.map X X' f ⊗ₐ F.map Y Y' g ≫ₐ (F.mul X' Y').hom =
      (F.mul X Y).hom ≫ₐ F.map _ _ (f.tensor g)
  assoc (X Y Z : PureWire c) :
    (F.mul X Y).hom ▷ₐ F Z ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ (X.tensor (Y.tensor Z))
        (fun _ u ↦ (u.1.1,u.1.2,u.2)) =
      (tAssoc _ _ _).hom ≫ₐ F X ◁ₐ (F.mul Y Z).hom ≫ₐ (F.mul _ _).hom
  braid (X Y : PureWire c) :
    (F.mul X Y).hom ≫ₐ F.move _ (Y.tensor X) (fun _ ↦ Prod.swap) =
      (tBraid (F X) (F Y)).hom ≫ₐ (F.mul Y X).hom
  lunit (X : PureWire c) :
    F.unit.hom ▷ₐ F X ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ X (fun _ ↦ Prod.snd) = (tLUnit (F X)).hom
  runit (X : PureWire c) :
    F X ◁ₐ F.unit.hom ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ X (fun _ ↦ Prod.fst) = (tRUnit (F X)).hom

def push {L : Ac} [Tensor L] (P : TFun K L) : Frame c L where
  obj X := P (F X)
  map X Y f := P.map (F.map X Y f)
  mul X Y := (P.mul (F X) (F Y)).trans (P.iso (F.mul X Y))
  unit := P.unit.trans (P.iso F.unit)

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
