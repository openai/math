module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches

/-!
# Matching returns across an arithmetic reversal

Labels are *not* inverted. We only require places and returns to match on
the retained primes on the target side, which may be further restricted.

Also a default construction `reverse` when every retained place has a
counterpart. On omitted primes it uses dummy constant labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {G H : Type}

structure ReverseOf (m' : PrimeMotion Q G) (m : PrimeMotion P G)
    (r : Reversal R S) : Prop where
  subset : m'.retained ⊆ m.retained
  reflects (p) (hp : p ∈ m'.retained) : r.Reflects (P.place p) (Q.place p)
  eq_h (p) (hp : p ∈ m'.retained) (e : P.Eval p) (f : Q.Eval p) :
    (reflects p hp).Matches e f → m'.h p f = m.h p e

def reverse (m : PrimeMotion P G) (Q : PrimePlaces S) (r : Reversal R S)
    (hr : ∀ p ∈ m.retained, r.Reflects (P.place p) (Q.place p)) : PrimeMotion Q G where
  retained := m.retained
  h p := open Classical in
    if hp : p ∈ m.retained then m.h p ∘ (hr p hp).symm.eval
    else fun _ ↦ m.h p ofNonempty

section
variable (m : PrimeMotion P G) (Q : PrimePlaces S) (r : Reversal R S)
  (hr : ∀ p ∈ m.retained, r.Reflects (P.place p) (Q.place p))

@[simp] lemma reverse_retained : (m.reverse Q r hr).retained = m.retained := rfl

lemma reverse_h {p} (hp : p ∈ m.retained) :
    (m.reverse Q r hr).h p = m.h p ∘ (hr p hp).symm.eval := dite_eq_left hp

lemma reverse_h_notMem {p} (hp : p ∉ m.retained) :
    (m.reverse Q r hr).h p = fun _ ↦ m.h p Classical.ofNonempty := dite_eq_right hp

end

namespace ReverseOf
variable {m : PrimeMotion P G} {m' : PrimeMotion Q G} {r : Reversal R S}

lemma alpha (h : m'.ReverseOf m r) (p) (hp : p ∈ m'.retained)
    (e : P.Eval p) (f : Q.Eval p) (hef : (h.reflects p hp).Matches e f) :
    m'.alpha p f = m.alpha p e := Prod.ext rfl (h.eq_h p hp e f hef)

lemma restrict (h : m'.ReverseOf m r) {s} (hs : s ⊆ m'.retained) :
    (m'.withSet s).ReverseOf m r where
  subset := hs.trans h.subset
  reflects p hp := h.reflects p (hs hp)
  eq_h p hp e f := h.eq_h p (hs hp) e f

lemma map (h : m'.ReverseOf m r) (F : G → H) : (m'.map F).ReverseOf (m.map F) r where
  subset := h.subset
  reflects := h.reflects
  eq_h p hp e f hef := congrArg F (h.eq_h p hp e f hef)

end ReverseOf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
