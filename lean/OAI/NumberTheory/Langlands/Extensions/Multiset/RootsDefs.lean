module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Multiset.Bind

/-!
# Multiset operations on eigenvalues

Shared basic definitions for use with characteristic polynomials, Satake roots
and Euler products.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset

variable {α : Type*}

/-- All pairwise products (eigenvalues for a tensor product), with multiplicity. -/
def tensor [Mul α] (s t : Multiset α) : Multiset α :=
  s.bind fun x ↦ t.map (x * ·)

/-- Sum of the `k`-th powers. -/
def powerSum [AddCommMonoid α] [Pow α ℕ] (s : Multiset α) (k : ℕ) : α :=
  (s.map (· ^ k)).sum

/-- Sum of the `k`-th powers, integer exponent. -/
def zpowerSum [AddCommMonoid α] [Pow α ℤ] (s : Multiset α) (k : ℤ) : α :=
  (s.map (· ^ k)).sum

end OAI.NumberTheory.Langlands.Extensions.Multiset
