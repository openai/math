module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.Base.Regular

/-! # Taking stages through returns -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
open Selection Meters Arith Filter

/-- Interface (only what is needed to select in fixed bases).
For the assertions about persistence of full physical systems
see elsewhere.

The script here is fixed (in particular, in case of sector tests,
all sets of tests are on a fixed tower). Each stage is
over a fixed loom, and we may use differing sets of required primes,
also outside the eventual target set.

Throughout we use markings at valid primes only.
-/
class Theory : Prop where
  carry [HaveSun] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] [∀ i, (A i).Regular] [B.Regular]
    {K : LabelKit} {o : Loom K} {T : Script K}
    (r : Base.Relay U A B) {D : I → Set Nat.Primes} {E : Set Nat.Primes}
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    (hne : ∀ i, (D i).Nonempty)
    (P : ∀ i, Swatch (A i) o T)
    (hp : ∀ i, (P i).Valid (D i))
    (hl : (∀ i, (P i).Level) ∨ Subsingleton I)
    (ht : (∀ i, (P i).Tight (D i)) ∨ Countable I) :
    ∃ Q : Swatch B o T, Q.Valid E ∧
      ((∀ i, (P i).Level) → Q.Level) ∧
      ((∀ i, (P i).Tight (D i)) → Q.Tight E) ∧
      ∀ d : Stencil T.samples, d.Valid T →
        ∀ p ∈ E, Marking.LiftsAt r (fun i => (P i).mark d) (Q.mark d) p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
