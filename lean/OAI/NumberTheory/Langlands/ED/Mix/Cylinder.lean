module

public import OAI.NumberTheory.Langlands.Mover

/-!
# Cylinder intersections

Vertical and horizontal cuts sharing a common wire. This module defines the
inputs for the main estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

section

variable {C : Ac} [SemTensor C] [Abel C] {X P Y : C}

/-- Extending the left cut to the common cylinder. -/
def ahead (A : Sb (X ⊗ₒ P)) (Y : C) : Sb ((X ⊗ₒ P) ⊗ₒ Y) :=
  (tRight Y).sub A

/-- Extending the right cut. -/
def behind (X : C) (B : Sb (P ⊗ₒ Y)) : Sb ((X ⊗ₒ P) ⊗ₒ Y) :=
  (tAssoc _ _ _).inv.push ((tLeft X).sub B)

/-- Intersection of the two cylinders. -/
def together (A : Sb (X ⊗ₒ P)) (B : Sb (P ⊗ₒ Y)) :=
  ahead A Y ⊓ behind X B

end

variable {W : Ac.{0}} [Tensor W] {R S : Arith}

structure Cylinder (F : TFun W R.B) (G : TFun W S.B) where
  X : R.Bundle
  P : W
  Y : S.Bundle
  A : (X.tensor (F.bundle P)).Cut
  B : ((G.bundle P).tensor Y).Cut

variable {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S}

def carry (M : m.Mover F G) (X : R.Bundle) (P : W) (a : (X.tensor (F.bundle P)).Cut) :
    ((m.bundle X).tensor (G.bundle P)).Cut :=
  (M.gen X P).push (m.g.sub a)

/-- A cut in an ambient bundle, our output type. -/
structure Patch (R : Arith) where
  V : R.Bundle
  u : V.Cut

namespace Patch

variable (X : Patch R)

def rank : ℝ := R.rank X.u.obj
def d : EReal := X.V.d X.u

/-- Equality of patched bundles up to isomorphism. -/
def Match (Y : Patch R) : Prop :=
  ∃ i : IsoA X.V.inB Y.V.inB, (R.gen.map i.hom).push X.u = Y.u

end Patch

/-- Move the left-cut then intersect cylinders. -/
def Cylinder.patch (D : Cylinder F G) (M : m.Mover F G) : Patch S where
  V := ((m.bundle D.X).tensor (G.bundle D.P)).tensor D.Y
  u := together (carry M D.X D.P D.A) D.B

end OAI.NumberTheory.Langlands.ED.Mix
