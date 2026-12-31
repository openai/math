module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

/-!
# Prime places reflected through an arithmetic reversal

An interface for a choice of target prime-place data over any given
reversal, reflecting every place and good wherever the source family
is good. No density hypothesis on either arithmetic.

Of course if target data, reflection and validity on the desired set
are already given, this convenience lemma isn't needed.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

class HaveReversePlaces : Prop where
  exists_reverse {R S : Arith} (P : PrimePlaces R) (r : Arith.Reversal R S) :
    ∃ Q : PrimePlaces S, (∀ p, r.Reflects (P.place p) (Q.place p)) ∧
      ∀ ⦃s⦄, P.ValidOn s → Q.ValidOn s

lemma PrimePlaces.exists_reverse [HaveReversePlaces] {R S : Arith}
    (P : PrimePlaces R) (r : Arith.Reversal R S) :
    ∃ Q : PrimePlaces S, (∀ p, r.Reflects (P.place p) (Q.place p)) ∧
      ∀ ⦃s⦄, P.ValidOn s → Q.ValidOn s :=
  HaveReversePlaces.exists_reverse ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections
