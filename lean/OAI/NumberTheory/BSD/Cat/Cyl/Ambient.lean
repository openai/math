module
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {S : AddSeed} {G : Stage} [G.Tensor]

/-- Ambient extension of a model, with a shared background object. -/
structure Ambient (M : S.Model G) where
  H : Stage
  [full : H.Full]
  [bounded : H.Bounded]
  [tensor : H.Tensor]
  [flat : H.TensorFlat]
  [tvol : H.TensorVol]
  F : AddFun G H
  [exactF : F.Exact]
  [monoidalF : F.Monoidal]
  volF (X : G.Obj) : (F.obj X).vol = X.vol
  b : H.Obj

namespace Ambient

attribute [instance] full bounded tensor flat tvol exactF monoidalF

variable {M : S.Model G} (A : Ambient M)

/-- The background functor `b ⊗ F`. -/
@[implicit_reducible] def act : AddFun G A.H := A.b.tensLeft.comp A.F

/-- The generators in the extension (without background). -/
@[implicit_reducible] def plain : S.Model A.H := M.post A.F

/-- The generators with background. -/
@[implicit_reducible] def model : S.Model A.H := M.post A.act

@[implicit_reducible] def obj (x : S.Obj) : A.H.Obj := A.model.obj x

def old {x : S.Obj} (U : (M.obj x).Cut) : (A.obj x).Cut := A.act.cut U

variable [S.Tensor] [M.Monoidal]

/-- The tensor identification for the generators without background.
Here defined explicitly to avoid a dependency. -/
def plainIso (x y : S.Obj) :
    A.plain.obj (x ⊗ₚ y) ≅ₒ A.plain.obj x ⊗ₒ A.plain.obj y :=
  (A.F.forTensorIso (M.tensIso x y)).trans (A.F.tensIso _ _)

/-- Identify `b (x y)` with `(b x) y`. -/
def rightIso (x y : S.Obj) :
    A.obj (x ⊗ₚ y) ≅ₒ A.obj x ⊗ₒ A.plain.obj y :=
  ((Obj.Iso.refl A.b).tens (A.plainIso x y)).trans (A.b.assoc _ _).symm

/-- Link form of `rightIso`. -/
def rightLink (x y : S.Obj) :
    (A.plain.obj y).tensRight.Link (A.obj x) (A.obj (x ⊗ₚ y)) :=
  ⟨(A.rightIso x y).symm⟩

/-- A right cylinder. -/
def right (y : S.Obj) {x} (U : (A.obj x).Cut) : (A.obj (x ⊗ₚ y)).Cut :=
  (A.rightLink x y).cut U

/-- A left cylinder. -/
def left (x : S.Obj) {y} (V : (A.obj y).Cut) : (A.obj (x ⊗ₚ y)).Cut :=
  (A.model.map (S.braid y x).hom).map (A.right x V)

variable {x y : S.Obj}

/-- The rectangle discrepancy, for volume-one backgrounds. -/
def disc (U : (A.obj x).Cut) (V : (A.obj y).Cut) : ℝ :=
  len (A.right y U ⊓ A.left x V) - len U * len V

def weave (P Q : (A.obj x).Cut) (U : (M.obj y).Cut) : (A.obj (x ⊗ₚ y)).Cut :=
  A.right y P ⊔ (A.right y Q ⊓ A.left x (A.old U))

end Ambient
end OAI.NumberTheory.BSD.Cat
