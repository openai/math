module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Tokens for finite diagrams (P1 EC construction)

A strong map acts strictly on these tokens; in particular we have tokens for
*witnesses*, e.g. of one object being a tensor product of two others. We
never need the map to be strict monoidal.

Here are the constructors, with the `.c` (coherent) or `.g` (generic) side explicit:
* `.obj.c X`
* `.arr.c f`
* `.mul.c i` (`i` an iso from `X ⊗ Y` to `Z`)
* `.unit.c i` (iso from unit)
* `.fiber i` (iso from generic fiber)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Token

inductive Side
  | c
  | g

namespace Side

@[instance_reducible] def cat (s : Side) (R : Arith) : Ac :=
  match s with
  | .c => R.C
  | .g => R.G

instance (s : Side) (R : Arith) : Abel (s.cat R) :=
  match s with
  | .c => R.abelC
  | .g => R.abelG

instance (s : Side) (R : Arith) : Tensor (s.cat R) :=
  match s with
  | .c => R.tensorC
  | .g => R.tensorG

@[instance_reducible] def functor {R S : Arith} (s : Side) (m : Map R S) : TFun (s.cat R) (s.cat S) :=
  match s with
  | .c => m.cT
  | .g => m.gT

end Side
end Token

open Token

/-- Tokens for the EC diagram argument. No quotient by isomorphism. -/
inductive Token (R : Arith)
  | obj (s : Side) (X : s.cat R)
  | arr (s : Side) {X Y : s.cat R} (f : Mor X Y)
  | mul (s : Side) {X Y Z : s.cat R} (i : IsoA (X ⊗ₒ Y) Z)
  | unit (s : Side) {X : s.cat R} (i : IsoA (tUnit (s.cat R)) X)
  | fiber {X : R.C} {P : R.G} (i : IsoA (R.η X) P)

/-- Action on tokens: transport witnesses by the structural isomorphisms. -/
def Map.token {R S : Arith} (m : Map R S) : R.Token → S.Token
  | .obj s X => .obj s (s.functor m X)
  | .arr s f => .arr s ((s.functor m).map f)
  | .mul s i => .mul s (((s.functor m).mul ..).trans ((s.functor m).iso i))
  | .unit s i => .unit s ((s.functor m).unit.trans ((s.functor m).iso i))
  | .fiber i => .fiber ((m.fiber.app _).trans (m.g.iso i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
