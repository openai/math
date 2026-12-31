module

public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import Mathlib.Data.EReal.Operations

/-!
# Input to the arithmetic envelope

Paper 1 (Prop. `amb:envelope`).

We slightly generalize: a type of symbols over each generic object, equipped
with zero, sum, unit, tensor (rather than the free expression language). No
metric hypotheses at this stage.

We also ask for fewer invariances: see `ProtoAdd` for the additive ones;
tensor structural isomorphisms on symbols are required to be integral both
ways (graph condition). Indeed, in the manuscript formulation, their graph
degrees follow by transporting the diagonal (which itself has the expected
degree by unimodular shear of an axis). Thus here we avoid imposing invariances
inside arbitrary larger expressions.

The needed product grid identities are only rectangles and L-shaped strips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Rectangle of two cuts in the generic category. -/
def Gen.rect (g : Gen) {X Y : g.G} (U : Sb X) (V : Sb Y) : Sb (X ⊗ₒ Y) :=
  (U.incl ⊗ₐ V.incl).range

/-- Tensor-compatible degrees on symbols, over a fixed generic category g. -/
structure ProtoTensor (g : Gen) extends ProtoAdd g.G where
  unit : Sym (tUnit g.G)
  tensor {X Y : g.G} : Sym X → Sym Y → Sym (X ⊗ₒ Y)
  lunit {X} (x : Sym X) : toProtoAdd.Respects (tensor unit x) x (tLUnit X)
  runit {X} (x : Sym X) : toProtoAdd.Respects (tensor x unit) x (tRUnit X)
  braid {X Y} (x : Sym X) (y : Sym Y) :
    toProtoAdd.Respects (tensor x y) (tensor y x) (tBraid X Y)
  assoc {X Y Z} (x : Sym X) (y : Sym Y) (z : Sym Z) :
    toProtoAdd.Respects (tensor (tensor x y) z) (tensor x (tensor y z)) (tAssoc X Y Z)
  distrib {X Y Z} (x : Sym X) (y : Sym Y) (z : Sym Z) :
    toProtoAdd.Respects (tensor (plus x y) z) (plus (tensor x z) (tensor y z))
      ((tRight Z).bipIso X Y)
  d_rect {X Y} (x : Sym X) (y : Sym Y) (U : Sb X) (V : Sb Y) :
    d x U ≠ ⊥ → d y V ≠ ⊥ →
    d (tensor x y) (g.rect U V) = g.rank U.obj * d y V + d x U * g.rank V.obj
  d_strip {X Y} (x : Sym X) (y : Sym Y) (U U' : Sb X) (V V' : Sb Y) :
    U ≤ U' → V ≤ V' → d x U ≠ ⊥ → d x U' ≠ ⊥ → d y V ≠ ⊥ → d y V' ≠ ⊥ →
    d (tensor x y) (g.rect U V' ⊔ g.rect U' V) + d (tensor x y) (g.rect U V) =
      d (tensor x y) (g.rect U V') + d (tensor x y) (g.rect U' V)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
