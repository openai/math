module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens

/-!
# Cameras

Arithmetic bundle viewed on a given underlying object, via a fiber functor
`g` out of all generics.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith
open scoped Ac

variable {C D : Ac} {T : Arith}

def Lens.tensor [Tensor C] [Tensor D] {f : TFun C D}
    {X Y : C} {A B : D} (i : Lens f.toAF X A) (j : Lens f.toAF Y B) :
    Lens f.toAF (X ⊗ₒ Y) (A ⊗ₒ B) :=
  ⟨(f.mul X Y).symm.trans (i.i.tensor j.i)⟩

variable [Tensor C]

/-- Bundle framed on X. -/
structure Cam (g : TFun T.G C) (X : C) where
  obj : T.B
  lens : Lens g.toAF (T.gen obj) X

namespace Cam

variable {g : TFun T.G C} {X Y : C} (x : Cam g X) (y : Cam g Y)

abbrev bundle : T.Bundle := x.obj

/-- Traversal in C. -/
def send (f : Mor x.obj y.obj) : Mor X Y :=
  x.lens.send y.lens (T.gen.map f)

/-- Tensor framing. -/
@[instance_reducible]
def tensor : Cam g (X ⊗ₒ Y) where
  obj := x.obj ⊗ₒ y.obj
  lens := x.lens.tensor y.lens

/-- Biproduct framing. -/
@[instance_reducible]
def plus : Cam g (bip X Y) where
  obj := bip x.obj y.obj
  lens := x.lens.plus y.lens

/-- Shift along an iso. -/
@[instance_reducible]
def shift (i : IsoA X Y) : Cam g Y where
  obj := x.obj
  lens := ⟨x.lens.i.trans i⟩

end Cam
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
