module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.BigOperators.Finprod


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

/-- Laurent matrices on cells `I → ℤ`. On an input orthant the matrix must be
row finite and have output supported on an orthant. -/
structure LM (I : Type) (A : Type*) [Ring A] where
  entry : (I → ℤ) → (I → ℤ) → A
  row (i b) : Set.Finite {j | b ≤ j ∧ entry i j ≠ 0}
  orthant (b : I → ℤ) : ∃ c, ∀ i j, b ≤ j → entry i j ≠ 0 → c ≤ i

/-- For convenience, ask for the matrix calculus itself together with the
results on seams etc.: ring operations / diagonal matrices / spectator axes,
behaving as expected entry by entry. The matrix product formula indeed needs
only finite sums: each right-factor column is supported in some orthant,
on which each left-factor row is finite. -/
class Calculus (A : Type*) [Ring A] where
  [ops : ∀ (I : Type), Ring (LM I A)]
  diagonal {I : Type} : ((I → ℤ) → A) →+* LM I A
  onAxes {I J : Type} : (I ↪ J) → LM I A →+* LM J A

  zero (I : Type) (i j) : (0 : LM I A).entry i j = 0
  add {I : Type} (x y : LM I A) (i j) : (x + y).entry i j = x.entry i j + y.entry i j
  one (I : Type) (i j) : (1 : LM I A).entry i j = if i = j then 1 else 0

  mul {I : Type} (x y : LM I A) (i j) :
    (x * y).entry i j = ∑ᶠ k, x.entry i k * y.entry k j
  diagonal_entry {I : Type} (f : (I → ℤ) → A) (i j) :
    (diagonal f).entry i j = if i = j then f i else 0
  onAxes_entry {I J : Type} (e : I ↪ J) (x : LM I A) (i j) :
    (onAxes e x).entry i j =
      if (∀ k ∉ Set.range e, i k = j k) then x.entry (i ∘ e) (j ∘ e) else 0

attribute [instance_reducible, instance] Calculus.ops

abbrev onAxes {A : Type*} [Ring A] [Calculus A] {I J : Type} :
    (I ↪ J) → LM I A →+* LM J A := Calculus.onAxes

abbrev diagonal {A : Type*} [Ring A] [Calculus A] {I : Type} :
    ((I → ℤ) → A) →+* LM I A := Calculus.diagonal

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
