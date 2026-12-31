module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Good coherent families

A good family admits a presentation by two UI families, one injecting into
the other. It need not itself be UI even in case it is a bundle family.

`GoodModel p` extends bundle transport in passage p to all good coherent
families as a tensor functor. It preserves short exact sequences and monos;
preservation of epis is *not* expected if the kernels are not good themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

/-- Presentation (the arrows are not part of the data). -/
def Good (U : UFrame I) (X : ∀ i, (R i).C) : Prop :=
  ∃ A B : ∀ i, (R i).Bundle, UI U A ∧ UI U B ∧
    ∀ᶠ i in U.f, ∃ f : Mor (A i).obj (B i).obj, ∃ g : Mor (B i).obj (X i), ShortExactA f g

structure GoodClosed (U : UFrame I) (R : I → Arith) : Prop where
  zero : Good U (R := R) (fun _ => 0)
  unit : Good U (R := R) (fun i => tUnit (R i).C)
  add {X Y : ∀ i, (R i).C} : Good U X → Good U Y → Good U (fun i => bip (X i) (Y i))
  mul {X Y : ∀ i, (R i).C} : Good U X → Good U Y → Good U (fun i => X i ⊗ₒ Y i)
  of_ui {A : ∀ i, (R i).Bundle} : UI U A → Good U (fun i => (A i).obj)

@[instance_reducible]
def GoodClosed.sub (h : GoodClosed U R) : FullSub (Ac.pi fun i => (R i).C) where
  mem X := Good U (R := R) X
  zero := h.zero
  add := h.add

instance (h : GoodClosed U R) : h.sub.MulClosed := ⟨h.mul⟩
instance (h : GoodClosed U R) : h.sub.UnitClosed := ⟨h.unit⟩

/-- Objects are the subtype of good families; arrows are tuples, no
identification. -/
abbrev GoodSeq (h : GoodClosed U R) := h.sub.cat

namespace GoodSeq

variable {h : GoodClosed U R} {X Y : GoodSeq h}

def coord (f : Mor X Y) (i : I) : Mor (X.1 i) (Y.1 i) :=
  (h.sub.incl.map f).coord i

def mor (X Y : GoodSeq h) (f : ∀ i, Mor (X.1 i) (Y.1 i)) : Mor X Y :=
  Ac.piMor (X := X.1) (Y := Y.1) f

end GoodSeq

/-- From UI bundle families to good coherent families. -/
@[instance_reducible]
def GoodClosed.ofBundle (h : GoodClosed U R) (k : UIClosed U R) :
    TFun (UISeq k) (GoodSeq h) :=
  h.sub.liftT (k.sub.preT (TFun.piMap fun i => (R i).objT))
    (fun X => h.of_ui (UISeq.ui X))

/-- A model extending bundle transport to good families.

We include rank compatibility as well as degree; finer compatibility on
generics for use in the core arithmetic limit is separate.
-/
structure GoodModel (p : Passage U R S) where
  closed : GoodClosed U R
  f : TFun (GoodSeq closed) S.C
  iso : TI (p.bundleT.seq S.objT) ((closed.ofBundle p.closed).seq f)

  deg (X : GoodSeq closed) :
    Tendsto (fun i => (R i).deg (X.1 i)) U.f (𝓝 (S.deg (f X)))
  rank (X : GoodSeq closed) :
    Tendsto (fun i => (R i).rank ((R i).η (X.1 i))) U.f (𝓝 (S.rank (S.η (f X))))
  cong {X Y : GoodSeq closed} {a b : Mor X Y} :
    (∀ᶠ i in U.f, GoodSeq.coord a i = GoodSeq.coord b i) → f.map a = f.map b
  mono {X Y : GoodSeq closed} {a : Mor X Y} :
    (∀ᶠ i in U.f, (GoodSeq.coord a i).Monic) → (f.map a).Monic
  ses {X Y Z : GoodSeq closed} {a : Mor X Y} {b : Mor Y Z} :
    (∀ᶠ i in U.f, ShortExactA (GoodSeq.coord a i) (GoodSeq.coord b i)) →
      ShortExactA (f.map a) (f.map b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
