module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Liftable
public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-!
# Recovery calculus API

Over a fixed passage:
* `RecoverRules` gives operations on recovered cuts.
* `RelRules` gives operations on rank-converging linear relations.
* `LiftRules` gives operations on relations recovering graphs: they compose,
  are preserved by spectators, and kernels and images recover under strictness.
  Also a characterization `Liftable` using only pre-limit rank and degree.

Assume `[RelAPI]` to use these in any passage.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

class RecoverRules (p : Passage U R S) : Prop where
  eventual {A B} {b : Bridge p A B} {X Y} (h : b.Recover X Y) :
    ∀ᶠ i in U.f, (A i).Rational (X i)
  congr {A B} {b : Bridge p A B} {X Y} (h : b.Recover X Y) {X' : ∀ i, (A i).Cut}
      (e : ∀ᶠ i in U.f, X i = X' i) :
    b.Recover X' Y
  recover_top {A B} (b : Bridge p A B) : b.Recover (fun _ => ⊤) ⊤
  recover_bot {A B} (b : Bridge p A B) : b.Recover (fun _ => ⊥) ⊥
  prod {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {X Y X' Y'} (h : b.Recover X Y)
      (h' : b'.Recover X' Y') :
    (b.bip b').Recover (fun i => (X i).prod (X' i)) (Y.prod Y')
  right {A B A' B'} {b : Bridge p A B} {X Y} (h : b.Recover X Y) (b' : Bridge p A' B') :
    (b.tensor b').Recover (fun i => (tRight (A' i).gen).sub (X i)) ((tRight B'.gen).sub Y)
  left {A B A' B'} {b : Bridge p A B} {X Y} (h : b.Recover X Y) (b' : Bridge p A' B') :
    (b'.tensor b).Recover (fun i => (tLeft (A' i).gen).sub (X i)) ((tLeft B'.gen).sub Y)
  lattice {A B} {b : Bridge p A B} {X Y X' Y'} (h : b.Recover X Y) (h' : b.Recover X' Y')
      (he : B.d (Y ⊓ Y') + B.d (Y ⊔ Y') = B.d Y + B.d Y') :
    b.Recover (fun i => X i ⊓ X' i) (Y ⊓ Y') ∧ b.Recover (fun i => X i ⊔ X' i) (Y ⊔ Y')

namespace Bridge
export RecoverRules (recover_top recover_bot)
namespace Recover
export RecoverRules (eventual congr prod right left lattice)
end Recover
end Bridge

class RelRules (p : Passage U R S) : Prop where
  unique {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r s t} (h : b.Rel b' r s)
      (k : b.Rel b' r t) :
    s = t
  congr {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r s} (h : b.Rel b' r s)
      {r' : ∀ i, RelA (A i).gen (A' i).gen} (e : ∀ᶠ i in U.f, r i = r' i) :
    b.Rel b' r' s
  le {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r s r' s'} (h : b.Rel b' r s)
      (h' : b.Rel b' r' s') (k : ∀ᶠ i in U.f, r i ≤ r' i) :
    s ≤ s'
  flip {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r s} (h : b.Rel b' r s) :
    b'.Rel b (fun i => (r i).flip) s.flip
  seq {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {c : Bridge p C D} {r s r' s'}
      (h : b.Rel b' r s) (h' : b'.Rel c r' s') :
    b.Rel c (fun i => r i ≫ᵣ r' i) (s ≫ᵣ s')
  prod {A B A' B' C D C' D'} {b : Bridge p A B} {b' : Bridge p A' B'} {c : Bridge p C D}
      {c' : Bridge p C' D'} {r s r' s'} (h : b.Rel b' r s) (h' : c.Rel c' r' s') :
    (b.bip c).Rel (b'.bip c') (fun i => (r i).prod (r' i)) (s.prod s')
  right {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {r s} (h : b.Rel b' r s)
      (c : Bridge p C D) :
    (b.tensor c).Rel (b'.tensor c)
      (fun i => (tRight (C i).gen).relMap (r i)) ((tRight D.gen).relMap s)
  left {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {r s} (h : b.Rel b' r s)
      (c : Bridge p C D) :
    (c.tensor b).Rel (c.tensor b')
      (fun i => (tLeft (C i).gen).relMap (r i)) ((tLeft D.gen).relMap s)
  push {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r s X Y} (h : b.Rel b' r s)
      (hX : b.Cut X Y) :
    b'.Cut (fun i => (r i).push (X i)) (s.push Y)

namespace Bridge
namespace Rel
export RelRules (unique congr le flip seq prod right left push)
end Rel
end Bridge

class LiftRules (p : Passage U R S) : Prop where
  congr {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r f} (h : b.Lifts b' r f)
      {r' : ∀ i, RelA (A i).gen (A' i).gen} (e : ∀ᶠ i in U.f, r i = r' i) :
    b.Lifts b' r' f
  lifts_mor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B')
      (f : ∀ i, Mor (A i).obj (A' i).obj) :
    b.Lifts b' (fun i => ((A i).map (A' i) (f i)).asRel) (b.mor b' f)
  liftable {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r f} (h : b.Lifts b' r f) :
    Liftable U A A' r
  exists_lifts {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') {r} (h : Liftable U A A' r) :
    ∃ f, b.Lifts b' r f
  seq {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {c : Bridge p C D} {r f s g}
      (h : b.Lifts b' r f) (h' : b'.Lifts c s g) :
    b.Lifts c (fun i => r i ≫ᵣ s i) (f ≫ₐ g)
  prod {A B A' B' C D C' D'} {b : Bridge p A B} {b' : Bridge p A' B'} {c : Bridge p C D}
      {c' : Bridge p C' D'} {r f s g} (h : b.Lifts b' r f) (h' : c.Lifts c' s g) :
    (b.bip c).Lifts (b'.bip c') (fun i => (r i).prod (s i)) (bip.map f g)
  right {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {r f} (h : b.Lifts b' r f)
      (c : Bridge p C D) :
    (b.tensor c).Lifts (b'.tensor c)
      (fun i => (tRight (C i).gen).relMap (r i)) (f ⊗ₐ aid D.obj)
  left {A B A' B' C D} {b : Bridge p A B} {b' : Bridge p A' B'} {r f} (h : b.Lifts b' r f)
      (c : Bridge p C D) :
    (c.tensor b).Lifts (c.tensor b')
      (fun i => (tLeft (C i).gen).relMap (r i)) (aid D.obj ⊗ₐ f)
  push_ker {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r f X Y} (h : b.Lifts b' r f)
      (hX : b.Recover X Y)
      (he : B'.d ((B.map B' f).push Y) + B.d ((B.map B' f).ker ⊓ Y) = B.d Y) :
    b'.Recover (fun i => (r i).push (X i)) ((B.map B' f).push Y) ∧
    b.Recover (fun i => (r i).ker ⊓ X i) ((B.map B' f).ker ⊓ Y)
  range_ker {A B A' B'} {b : Bridge p A B} {b' : Bridge p A' B'} {r f} (h : b.Lifts b' r f)
      (hf : IsBundle f.range.quot) :
    b'.Recover (fun i => (r i).range) (B.map B' f).range ∧
    b.Recover (fun i => (r i).ker) (B.map B' f).ker

namespace Bridge
export LiftRules (lifts_mor exists_lifts)
namespace Lifts
export LiftRules (congr liftable seq prod right left push_ker range_ker)
end Lifts
end Bridge

/-- Recovery calculus for every passage. -/
class RelAPI : Prop where
  recover {I : Type} {U : UFrame I} {R : I → Arith} {S} (p : Passage U R S) : RecoverRules p
  rel {I : Type} {U : UFrame I} {R : I → Arith} {S} (p : Passage U R S) : RelRules p
  lifts {I : Type} {U : UFrame I} {R : I → Arith} {S} (p : Passage U R S) : LiftRules p

attribute [instance] RelAPI.recover RelAPI.rel RelAPI.lifts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
