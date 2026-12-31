module

public import OAI.NumberTheory.Langlands.AF.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Based maps

A constant system over additive category `C` in an arithmetic `R` means a
symmetric monoidal functor `F : TFun C R.B` to bundles. For just-additive
applications, `F : AF C R.B`.

A based map from constant system F in R to F' in S (over *the same* wires)
is an arithmetic map equipped with a natural isomorphism matching constants.
We have the following flavors:

* `BasedAddMap`: additive only.
* `BasedTMap`: tensor, but needn't preserve degree/rank.
* `BasedMap`: tensor and preserves degree and rank.

For change of wires along functor `i`, just take the composite on target side:
a `BasedMap F (i.seq F')`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R S : Arith}

/-- Additive map equipped with a comparison on wires. -/
structure BasedAddMap (F : AF C R.B) (F' : AF C S.B) extends AddMap R S where
  iso : AI (F.seq toAddMap.bundleAF) F'

namespace BasedAddMap

variable {F : AF C R.B} {F' : AF C S.B} (m : BasedAddMap F F')

/-- Comparison isomorphism on a wire on the coherent side. -/
def ciso (X : C) : IsoA (m.c (F.bundle X).obj) (F'.bundle X).obj :=
  S.obj.iso (m.iso.app X)

/-- Comparison isomorphism on a wire on the generic side. -/
def giso (X : C) : IsoA (m.g (F.bundle X).gen) (F'.bundle X).gen :=
  S.gen.iso (m.iso.app X)

/-- Effect on generic cuts in wires. -/
def cut {X : C} (p : (F.bundle X).Cut) : (F'.bundle X).Cut :=
  (m.giso X).hom.push (m.g.sub p)

/-- Effect on integral cuts in wires. -/
def sub {X : C} (p : Sb (F.bundle X).obj) : Sb (F'.bundle X).obj :=
  (m.ciso X).hom.push (m.c.sub p)

end BasedAddMap

variable [Tensor C]

/-- Map with tensor comparison. -/
structure BasedTMap (F : TFun C R.B) (F' : TFun C S.B)
    extends BasedAddMap F.toAF F'.toAF, TMap R S where
  iso_mul (X Y : C) :
    ((F.seq toTMap.bundleT).mul X Y).hom ≫ₐ (iso.app _).hom =
      (iso.app X).hom ⊗ₐ (iso.app Y).hom ≫ₐ (F'.mul X Y).hom
  iso_unit :
    (F.seq toTMap.bundleT).unit.hom ≫ₐ (iso.app _).hom = F'.unit.hom

/-- Also preserving rank and degree. -/
structure BasedMap (F : TFun C R.B) (F' : TFun C S.B)
    extends BasedTMap F F', Map R S

def BasedTMap.tiso {F : TFun C R.B} {F' : TFun C S.B} (m : BasedTMap F F') :
    TI (F.seq m.bundleT) F' := ⟨⟨m.iso, m.iso_mul⟩, m.iso_unit⟩

section

variable {F : TFun C R.B} {F' : TFun C S.B}

/-- Constructor from a tensor comparison. -/
@[instance_reducible] def TMap.based (m : TMap R S) (i : TI (F.seq m.bundleT) F') :
    BasedTMap F F' where
  toTMap := m
  iso := i.toAI
  iso_mul := i.mul
  iso_unit := i.unit

/-- Constructor from a tensor comparison. -/
@[instance_reducible] def Map.based (m : Map R S) (i : TI (F.seq m.bundleT) F') :
    BasedMap F F' where
  toMap := m
  iso := i.toAI
  iso_mul := i.mul
  iso_unit := i.unit

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
