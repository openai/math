module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Pack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs

/-!
# Amplification

Given data on pack P, we tensor by another pack Q (amplifier) to get data on P*Q.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Pack
universe u
variable {C : Sheet} [C.Tensor] {I J : Type u}
variable (P Q : Pack C I J)

/-- From tensor of pair objects to pair object of product pack. -/
def link (i : I) (j : J) : C.Arr :=
  (P.l i).interchange (P.r j) (Q.l i) (Q.r j)

def unlink (i : I) (j : J) : C.Arr :=
  (P.l i).interchange (Q.l i) (P.r j) (Q.r j)

def amp [C.Rectangle] (U : I → J → C.Cut) (i : I) (j : J) : C.Cut :=
  (P.link Q i j).map (U i j * (Q.obj i j).full)

def ampArr (f : I → J → C.Arr) (i : I) (j : J) : C.Arr :=
  P.link Q i j ⊚ f i j * (Q.obj i j).id ⊚ P.unlink Q i j

/-- The amplifier that doubles each left site. -/
def bit : Pack C I J := ⟨fun _ => 1 ⊞ 1, fun _ => 1⟩

/-- Inclusions and projections at left sites. -/
def in0 (i : I) : C.Arr := (P.l i).id * (1 : C.Ob).inl 1
def in1 (i : I) : C.Arr := (P.l i).id * (1 : C.Ob).inr 1
def out0 (i : I) : C.Arr := (P.l i).id * (1 : C.Ob).fst 1
def out1 (i : I) : C.Arr := (P.l i).id * (1 : C.Ob).snd 1

/-- At pair objects. -/
def i0 (i : I) (j : J) : C.Arr := P.in0 i * (P.r j).id
def i1 (i : I) (j : J) : C.Arr := P.in1 i * (P.r j).id
def p0 (i : I) (j : J) : C.Arr := P.out0 i * (P.r j).id
def p1 (i : I) (j : J) : C.Arr := P.out1 i * (P.r j).id

end Pack
end OAI.NumberTheory.BSD.RADCOM.MRP
