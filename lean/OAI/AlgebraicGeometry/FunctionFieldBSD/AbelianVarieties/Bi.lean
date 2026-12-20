module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsDual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Sec

/-!
# Pair lines

`IsBi A D P` is biadditivity of the line class P on A × D,
tested on points with values in any scheme. `P.eval x y` gives the
line class evaluated at sections x,y. For API see BiAPI.

`DualPair A D P` requires A,D abelian schemes, P biadditive,
and P identifies D with Pic⁰(A) in every fiber.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T X : Scheme.{0}} {A D : AGp S} {s : X ⟶ S}

namespace Bi

/-- Pull the line to X with a pair of sections. -/
def eval (P : Bi A D) (x : Sec A s) (y : Sec D s) : X.Pic :=
  (x.tup y).hom.picMap P

/-- Pull along a pair of homomorphisms. -/
def pull (P : Bi A D) {A' D' : AGp S} (a : A' ⟶ A) (d : D' ⟶ D) : Bi A' D' :=
  (prodMap a d).alg.hom.picMap P

/-- Exchange arguments. -/
def swap (P : Bi A D) : Bi D A :=
  (pair (snd D A) (fst D A)).alg.hom.picMap P

/-- Base change along cartesian squares. -/
def base (P : Bi A D) {u : T ⟶ S} {A' D' : AGp T} (a : Cart u A' A) (d : Cart u D' D) :
    Bi A' D' :=
  (a.prod d).alg.hom.picMap P

end Bi

structure IsBi (A D : AGp S) (P : Bi A D) : Prop where
  add_left {X : Scheme} {s : X ⟶ S} (x x' : Sec A s) (y : Sec D s) :
    P.eval (x + x') y = P.eval x y + P.eval x' y
  add_right {X : Scheme} {s : X ⟶ S} (x : Sec A s) (y y' : Sec D s) :
    P.eval x (y + y') = P.eval x y + P.eval x y'

structure DualPair (A D : AGp S) (P : Bi A D) : Prop where
  left : A.AbVar
  right : D.AbVar
  bi : IsBi A D P
  fiber {k : Type} [Field k] {u : Sp k ⟶ S} {A' D' : AGp (Sp k)}
    (a : Cart u A' A) (d : Cart u D' D) : IsDual A' D' (P.base a d)

end OAI.NumberTheory.Transcendence.AGp
