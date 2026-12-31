module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ground
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Realizing wires by arrays

A `Realization` supplies a bridge from every array of the appropriate size
and energy to the chosen wire realization. Arrow passage along these bridges
realizes the matrix action and the unitary and binary structural isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith Filter
open scoped Ac

variable {I : Type} {c : Clock I} {R : I → Arith} {S : Arith}

/-- System of biproduct coordinates representing a wire. -/
def Coordinates (J : ∀ i, Ribbon (R i).B) (X : PureWire c) :=
  (i : I) → BiproData (fun _ : X.idx i => (J i).obj (X.energy i))

namespace Coordinates

def standard (J : ∀ i, Ribbon (R i).B) (X : PureWire c) : Coordinates J X :=
  fun _ => biproData _

variable {J : ∀ i, Ribbon (R i).B} {X Y : PureWire c}

-- Applying a named Coordinates works by reduction.
@[instance_reducible]
def arr (a : Coordinates J X) (i : I) : (R i).Bundle := (a i).obj

/-- Array maps realize wire matrices on coordinates. -/
def IsMap (a : Coordinates J X) (b : Coordinates J Y)
    (f : ∀ i, Mor (a i).obj (b i).obj) (m : X.Mat Y) : Prop :=
  ∀ᶠ i in c.U.f, ∀ j k,
    (a i).incl j ≫ₐ f i ≫ₐ (b i).proj k = m i k j • (J i).change _ _

/-- Array maps realize tensor juxtaposition on coordinates. -/
def IsMul (a : Coordinates J X) (b : Coordinates J Y) (t : Coordinates J (X.tensor Y))
    (f : ∀ i, Mor ((a i).obj ⊗ₒ (b i).obj) (t i).obj) : Prop :=
  ∀ᶠ i in c.U.f, ∀ j k,
    (a i).incl j ⊗ₐ (b i).incl k ≫ₐ f i =
      ((J i).mul (X.energy i) (Y.energy i)).hom ≫ₐ (t i).incl (j,k)

def IsUnit (a : Coordinates J c.unit)
    (f : ∀ i, Mor (tUnit (R i).B) (a i).obj) : Prop :=
  ∀ᶠ i in c.U.f, f i = (J i).unit.hom ≫ₐ (a i).incl ()

end Coordinates

/-- Realization of array matrices and the symmetric structure. -/
structure Frame.Realization (F : Frame c S.B) (J : ∀ i, Ribbon (R i).B)
    (p : Passage c.U R S) where
  bridge {X : PureWire c} (a : Coordinates J X) : Bridge p a.arr (F.bun X)
  map {X Y : PureWire c} (a : Coordinates J X) (b : Coordinates J Y)
    (f) (m) (hf : a.IsMap b f m) :
    (bridge a).mor (bridge b) f = F.map X Y m
  mul {X Y : PureWire c} (a : Coordinates J X) (b : Coordinates J Y)
    (t : Coordinates J (X.tensor Y)) (f) (hf : a.IsMul b t f) :
    ((bridge a).tensor (bridge b)).mor (bridge t) f = (F.mul X Y).hom
  unit (a : Coordinates J c.unit) (f) (hf : a.IsUnit f) :
    p.unit.mor (bridge a) f = F.unit.hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
