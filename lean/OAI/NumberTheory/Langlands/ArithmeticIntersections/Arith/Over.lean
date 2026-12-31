module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Constructions over prescribed generics

Sometimes the generic category is specified in advance while the arithmetic
is to be constructed (or existentially quantified). To avoid transports
along equalities, we use structures which are just variants of `Arith` with
the generic data as parameters. Similarly for maps of arithmetics.

The main `Arith` structure is kept flat. So for an arithmetic R, we can
infer R by unification against (say) the type of a generic object `X : R.G`.
When using multiple arithmetics over the same generic category, this inference
is ambiguous and you may need explicit annotations (e.g. `(R := r.toArith)`).
We use `instance_reducible` as in much of the basic Ac API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- The generic data of an arithmetic category. -/
structure Gen where
  G : Ac.{0}
  [abelG : Abel G]
  [qlinearG : QLinear G]
  [tensorG : Tensor G]
  exact_leftG : ∀ P : G, (tLeft P).Exact
  rank : G → ℝ
  rank_exact : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    rank Y = rank X + rank Z
  rank_pos : ∀ ⦃P⦄, ¬ IsZeroA P → 0 < rank P
  rank_unit : rank (tUnit G) = 1
  rank_tensor : ∀ P Q, rank (P ⊗ₒ Q) = rank P * rank Q

attribute [instance] Gen.abelG Gen.qlinearG Gen.tensorG

/-- Extract the generic data. -/
@[instance_reducible] def toGen (R : Arith) : Gen := { R with }

/-- An arithmetic over a fixed generic category. -/
structure Gen.Over (g : Gen) where
  C : Ac.{0}
  [abelC : Abel C]
  [qlinearC : QLinear C]
  [tensorC : Tensor C]
  ηT : TFun C g.G
  exact : ηT.toAF.Exact
  rightExact_left : ∀ X : C, (tLeft X).RightExact
  deg : C → ℝ
  deg_exact : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    deg Y = deg X + deg Z
  tors_max' : ∀ X : C, ∃ U : Sb X, IsZeroA (ηT U.obj) ∧
    ∀ V : Sb X, IsZeroA (ηT V.obj) → V ≤ U
  cover' : ∀ X : C, ∃ (A : C) (p : Mor A X), DetectInto ηT.toAF A ∧ p.Epic
  unit_bundle' : DetectInto ηT.toAF (tUnit C)
  deg_pos' : ∀ X : C, IsZeroA (ηT X) → ¬ IsZeroA X → 0 < deg X
  exact_left' : ∀ A, DetectInto ηT.toAF A → (tLeft A).Exact
  bundle_tensor' : ∀ A B, DetectInto ηT.toAF A → DetectInto ηT.toAF B →
    DetectInto ηT.toAF (A ⊗ₒ B)
  deg_tensor' : ∀ A X, DetectInto ηT.toAF A →
    deg (A ⊗ₒ X) = g.rank (ηT A) * deg X + deg A * g.rank (ηT X)

/-- Viewing an arithmetic over g as an arithmetic. -/
@[instance_reducible] def Gen.Over.toArith {g : Gen} (R : g.Over) : Arith := { g, R with }

@[instance_reducible] def over (R : Arith) : R.toGen.Over := { R with }

variable {R S : Arith}

/-- An `AddMap` over a prescribed generic functor. -/
structure AddOver (R S : Arith) (g : AF R.G S.G) where
  c : AF R.C S.C
  fiber : AI (c.seq S.η) (R.η.seq g)
  exactC : c.Exact
  exactG : g.Exact
  isBundle : ∀ {X : R.C} [IsBundle X], IsBundle (c X)

/-- A `TMap` over a prescribed generic tensor functor. -/
structure TOver (R S : Arith) (g : TFun R.G S.G) extends AddOver R S g.toAF where
  tc : c.Monoidal
  fiber_mul : ∀ X Y : R.C,
    (S.ηT.mul _ _).hom ≫ₐ S.η.map (tc.mul X Y).hom ≫ₐ (fiber.app _).hom =
    (fiber.app X).hom ⊗ₐ (fiber.app Y).hom ≫ₐ
      (g.mul _ _).hom ≫ₐ g.map (R.ηT.mul X Y).hom
  fiber_unit :
    S.ηT.unit.hom ≫ₐ S.η.map tc.unit.hom ≫ₐ (fiber.app _).hom =
    g.unit.hom ≫ₐ g.map R.ηT.unit.hom

/-- A `Map` over a prescribed generic tensor functor. -/
structure MapOver (R S : Arith) (g : TFun R.G S.G) extends TOver R S g where
  rank_eq (P : R.G) : S.rank (g P) = R.rank P
  deg_eq (X : R.C) : S.deg (c X) = R.deg X

@[instance_reducible]
def AddOver.map {g} (m : AddOver R S g) : AddMap R S := { m with g }

@[instance_reducible]
def TOver.map {g} (m : TOver R S g) : TMap R S :=
  { m with g := g.toAF, tg := g.monoidal }

@[instance_reducible]
def MapOver.map {g} (m : MapOver R S g) : Map R S :=
  { m with g := g.toAF, tg := g.monoidal }

@[instance_reducible]
def AddMap.over (m : AddMap R S) : AddOver R S m.g := { m with }

@[instance_reducible]
def TMap.over (m : TMap R S) : TOver R S m.gT := { m with }

@[instance_reducible]
def Map.over (m : Map R S) : MapOver R S m.gT := { m with }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
