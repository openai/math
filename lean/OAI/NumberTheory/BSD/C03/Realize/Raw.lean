module

public import OAI.NumberTheory.BSD.C03.Realize.Console
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize

structure Raw {V : Type} (ν : V → ℝ) where
  G : Stage
  [full : G.Full]
  [bounded : G.Bounded]
  [tensor : G.Tensor]
  [vol : G.TensorVol]
  [flat : G.TensorFlat]

  P : AddSeed.{1,1}
  [pTensor : P.Tensor]
  F : P.Model G
  [monoidal : F.Monoidal]

  con (x : P.Obj) : Console ν (F.obj x).Cut
  h (x : P.Obj) : (F.obj x).Cut → WithTop ℝ
  latProd {x y : P.Obj} {v} :
    (con x).Lat v → (con y).Lat v → (con (P.prod x y)).Lat v
  latTens {x y : P.Obj} {v} :
    (con x).Lat v → (con y).Lat v → (con (x ⊗ₚ y)).Lat v

namespace Raw

attribute [instance] full bounded tensor vol flat pTensor monoidal

variable {V : Type} {ν : V → ℝ} (R : Raw ν)

abbrev Cut (x : R.P.Obj) := (R.F.obj x).Cut
abbrev Lat (x : R.P.Obj) (v : V) := (R.con x).Lat v
abbrev J (x : R.P.Obj) := (R.con x).J

def graph {x y : R.P.Obj} (f : x ⟶ₚ y) : R.Cut (R.P.prod x y) :=
  (R.F.prodIso x y).symm.hom.map (R.F.map f).graph

def prodCut {x y : R.P.Obj} (X : R.Cut x) (Y : R.Cut y) : R.Cut (R.P.prod x y) :=
  (R.F.prodIso x y).symm.hom.map (X.prod Y)

def box {x y : R.P.Obj} (X : R.Cut x) (Y : R.Cut y) : R.Cut (x ⊗ₚ y) :=
  (R.F.tensIso x y).symm.hom.map (X ⊗ₛ Y)

def left (x y : R.P.Obj) (X : R.Cut x) : R.Cut (x ⊗ₚ y) := R.box X ⊤

def right (x y : R.P.Obj) (Y : R.Cut y) : R.Cut (x ⊗ₚ y) := R.box ⊤ Y

def cross {x y : R.P.Obj} (X : R.Cut x) (Y : R.Cut y) : R.Cut (x ⊗ₚ y) :=
  R.left x y X ⊔ R.right x y Y

abbrev Heights := ∀ x, R.Cut x → WithTop ℝ

structure Legal (k : R.Heights) : Prop where
  nonneg (x X) : 0 ≤ k x X
  bot (x) : k x ⊥ = 0
  top (x) : k x ⊤ = 0
  lsc (x) : LowerSemicontinuous (k x)
  angle (x) : (R.con x).Angle (k x)
  prod {x y} (X Y) :
    k (R.P.prod x y) (R.prodCut X Y) = k x X + k y Y

structure Candidate (k : R.Heights) : Prop extends R.Legal k where
  le (x X) : k x X ≤ R.h x X
  iso {x y} (e : x ≅ₚ y) (X) :
    k y ((R.F.map e.hom).map X) = k x X
  left (x y X) :
    k (x ⊗ₚ y) (R.left x y X) ≤ ↑(R.F.obj y).vol * k x X
  right (x y Y) :
    k (x ⊗ₚ y) (R.right x y Y) ≤ ↑(R.F.obj x).vol * k y Y

def Rigid : Prop :=
  ∀ k, R.Candidate k → ∀ x X, k x X = R.h x X

/-- The local credit on the graph is as if the isomorphism carried
lattice `u` to `w`. -/
def Carries {x y} (e : x ≅ₚ y) {v} (u : R.Lat x v) (w : R.Lat y v) : Prop :=
  len u = len w ∧
  R.J (R.P.prod x y) v (R.graph e.hom) (R.latProd u w) = len u

/-- Data already using homogeneous rows and product grids. -/
class Base : Prop extends R.Legal R.h where
  generates : R.F.Generates
  unit_divisible (n : ℕ) : ∃ f : R.P.unit ⟶ₚ R.P.unit, (n+1) • f = R.P.id _
  scaler (r : ℝ) : 0 < r →
    ∃ x y, (R.F.obj x).vol = r ∧ Nonempty (x ⊗ₚ y ≅ₚ R.P.unit) ∧
      R.P.braid x x = .refl _ ∧ R.P.braid y y = .refl _

  dense (x) : Dense {X | R.h x X ≠ ⊤}

  h_box {x y X Y} : R.h x X ≠ ⊤ → R.h y Y ≠ ⊤ →
    R.h (x ⊗ₚ y) (R.box X Y) = ↑(len Y) * R.h x X + ↑(len X) * R.h y Y
  h_cross {x y X Y} : R.h x X ≠ ⊤ → R.h y Y ≠ ⊤ →
    R.h (x ⊗ₚ y) (R.cross X Y) + R.h (x ⊗ₚ y) (R.box X Y) =
      R.h (x ⊗ₚ y) (R.left x y X) + R.h (x ⊗ₚ y) (R.right x y Y)

  latProd_zero (x y v) : R.latProd (0 : R.Lat x v) (0 : R.Lat y v) = 0
  latTens_zero (x y v) : R.latTens (0 : R.Lat x v) (0 : R.Lat y v) = 0
  latTens_mono {x y v} (u : R.Lat x v) : Monotone (α := R.Lat y v) (R.latTens u)
  shift_latTens {x y v} (u : R.Lat x v) (w : R.Lat y v) (s t) :
    R.latTens (shift u s) (shift w t) = shift (R.latTens u w) (s+t)

  J_prod {x y v} (X Y u w) :
    R.J (R.P.prod x y) v (R.prodCut X Y) (R.latProd u w) =
      R.J x v X u + R.J y v Y w
  J_box {x y v X Y} (u w) : R.h x X ≠ ⊤ → R.h y Y ≠ ⊤ →
    R.J (x ⊗ₚ y) v (R.box X Y) (R.latTens u w) =
      len Y * R.J x v X u + len X * R.J y v Y w
  J_cross {x y v X Y} (u w) : R.h x X ≠ ⊤ → R.h y Y ≠ ⊤ →
    R.J (x ⊗ₚ y) v (R.cross X Y) (R.latTens u w) +
        R.J (x ⊗ₚ y) v (R.box X Y) (R.latTens u w) =
      R.J (x ⊗ₚ y) v (R.left x y X) (R.latTens u w) +
        R.J (x ⊗ₚ y) v (R.right x y Y) (R.latTens u w)
  J_diag {x v} (u w) :
    R.J (R.P.prod x x) v (R.graph (R.P.id x)) (R.latProd u w) = len (u ⊓ w)

end Raw
end OAI.NumberTheory.BSD.Realize
