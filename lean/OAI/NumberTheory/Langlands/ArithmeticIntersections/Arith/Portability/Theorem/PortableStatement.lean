module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Away

/-!
# Portable: calculus:portable (statement)

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

/-- See also:

* `lower_bounds` and `amplified_slope` (minimality)
* `law_copy`, `has_copy`, `Sizes.copy`
* `ordinary` (ordinary base meets hypotheses)

Apply to the dense trimmed ultrapower in the premise: **same** already
gives the conclusions there. For a further ultrapower if desired, apply
**same** once more with base this first ultrapower; **move** verifies
the accessibility premise (`Accessible`) once more, **escape** lets us
still prescribe at the same places (or prescribe instead any new set
with the escape property), and `law_copy` identifies the original law.
-/
structure Theorem : Prop where
  same {R S L : Arith} [Compatible R] [Full S] [Trimmed S] {I : Type} {U : UFrame I}
    [U.CI] {s : Map S L} (l : ALim U (fun _ => R) s) {A : R.Bundle} {B : S.Bundle}
    (b : Bridge l.pass (fun _ => A) B) {V : Set R.Place} :
    Sizes S → Escapes V → Accessible B → Correctable B A.slope (copies l.pass V)
  move {R S : Arith} [IsDense R] [Trimmed R] {I : Type} {U : UFrame I}
    {p : Passage U (fun _ => R) S} {A : R.Bundle} {B : S.Bundle}
    (b : Bridge p (fun _ => A) B) :
    Accessible A → Accessible B
  escape {R S : Arith} {I : Type} {U : UFrame I} [U.CI]
    (p : Passage U (fun _ => R) S) {V : Set R.Place} :
    Escapes V → Escapes (copies p V)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
