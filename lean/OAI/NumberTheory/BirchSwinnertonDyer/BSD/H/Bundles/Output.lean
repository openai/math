module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Decorated extension theorem, output
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    (s : Scheme D F)


variable (F) in
/-- New category with a common ambient with the old one.
We use the ambient for comparing cuts, not assuming every old object
or morphism will appear in the new category. -/
structure Span where
  -- new category
  B : Type u
  [cat : SmallCategory B]
  [ab : Abelian B]
  [lenB : Length B]
  [complete : Length.Complete B]
  [mon : MonoidalCategory B]
  [sym : SymmetricCategory B]
  [lin : Linear ℚ B]
  [exactB : TensorExact B]
  [mult : Length.Multiplicative B]
  P : R ⥤ B
  [add : P.Additive]
  [braided : P.Braided]
  -- common ambient (no ambient tensor structure)
  I : Type u
  [catI : SmallCategory I]
  [abI : Abelian I]
  [lenI : Length I]
  [completeI : Length.Complete I]
  old : G ⥤ I
  [addOld : old.Additive]
  [lexOld : PreservesFiniteLimits old]
  [rexOld : PreservesFiniteColimits old]
  len_old X : len (old.obj X) = len X
  fresh : B ⥤ I
  [addFresh : fresh.Additive]
  [lexFresh : PreservesFiniteLimits fresh]
  [rexFresh : PreservesFiniteColimits fresh]
  len_fresh X : len (fresh.obj X) = len X
  iso : F ⋙ old ≅ P ⋙ fresh

namespace Span

attribute [instance] Span.cat Span.ab Span.lenB Span.complete Span.mon Span.sym Span.lin
  Span.exactB Span.mult Span.add Span.braided
  Span.catI Span.abI Span.lenI Span.completeI
  Span.addOld Span.lexOld Span.rexOld Span.addFresh Span.lexFresh Span.rexFresh

/-- Matching in the common ambient. -/
def Match (e : Span F) {X} (a : Subobject (F.obj X)) (b : Subobject (e.P.obj X)) : Prop :=
  (a.fmap e.old).push (e.iso.app X).hom = b.fmap e.fresh

end Span

variable [MonoidalCategory G] [F.LaxMonoidal] {s}

/-- Conclusion of the decorated extension theorem. -/
structure Extension (r : Ready s) extends Span F where
  scheme : Scheme D P
  /-- The tilted tensor criterion (see also `Scheme.Framed`). -/
  framed {X Y} (x : D.Mark X) (y : D.Mark Y) :
    Frame (scheme.degree x) (scheme.degree y) (scheme.degree (D.mul x y))
      (leftCut P Y) (rightCut P X)

  /-- Every old rational cut appears in the extension. -/
  exists_match {X} (x : D.Mark X) (a) : (s.degree x).Rat a → ∃ b, toSpan.Match a b
  match_left {X} {a b} (h : toSpan.Match (X := X) a b) (Y : R) :
    toSpan.Match (leftCut F Y a) (leftCut P Y b)
  match_right {Y} {a b} (h : toSpan.Match (X := Y) a b) (X : R) :
    toSpan.Match (rightCut F X a) (rightCut P X b)

  /-- Total degree unchanged. -/
  top {X} (x : D.Mark X) : scheme.degree x ⊤ = s.degree x ⊤
  /-- Base marks remain neutral. -/
  base_nonpos (X) (b) : scheme.degree (r.base X) b ≤ 0
  /-- Degree increases. -/
  lower {X} (x : D.Mark X) {a b} (h : toSpan.Match a b) :
    s.degree x a ≤ scheme.degree x b
  /-- But differences from changing the mark remain as before. -/
  difference {X} (x y : D.Mark X) {a b} (h : toSpan.Match a b) (ha : (s.degree x).Rat a) :
    (scheme.degree x).val b - (scheme.degree y).val b =
      (s.degree x).val a - (s.degree y).val a

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
