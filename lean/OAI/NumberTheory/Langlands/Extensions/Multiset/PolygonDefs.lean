module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Polygons and majorization of multisets

We read a multiset as the slopes of a convex polygon (unit horizontal step).
Its ordinates, at integer abscissae, are sums of least entries.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α : Type*}

/-- Multiset of values on an initial segment. -/
def tabulate (n : ℕ) (f : ℕ → α) : Multiset α := (range n).map f

section

variable [LinearOrder α] [Zero α]

/-- Sorted entry at a **zero-based** index (zero outside the range). -/
def orderStat (s : Multiset α) (i : ℕ) : α :=
  ((s.sort (· ≤ ·))[i]?).getD 0

/-- Least `k` entries (or all, if `k` is too large). -/
def firstN (s : Multiset α) (k : ℕ) : Multiset α :=
  tabulate (min k s.card) s.orderStat

/-- Greatest `k` entries (or all, if `k` is too large). -/
def lastN (s : Multiset α) (k : ℕ) : Multiset α :=
  tabulate (min k s.card) (fun i ↦ s.orderStat (s.card - k + i))

end

variable [LinearOrder α]

section

variable [AddCommMonoid α]

/-- Sum of `k` least entries (or all, if `k` is too large). -/
def lowSum (s : Multiset α) (k : ℕ) : α :=
  (s.firstN k).sum

/-- Sum of `k` greatest entries (or all, if `k` is too large). -/
def highSum (s : Multiset α) (k : ℕ) : α :=
  (s.lastN k).sum

/-- Majorization in the equal-cardinality, equal-total sense. The less dispersed
argument comes first; its polygon lies higher. -/
structure MajorizedBy (s t : Multiset α) : Prop where
  card_eq : s.card = t.card
  sum_eq : s.sum = t.sum
  low (k : ℕ) : t.lowSum k ≤ s.lowSum k

end

/-- Pair with own reversal and take differences, least minus greatest etc. -/
def spread [AddCommGroup α] (s : Multiset α) : Multiset α :=
  tabulate s.card fun i ↦ s.orderStat i - s.orderStat (s.card - 1 - i)

end OAI.NumberTheory.Langlands.Extensions.Multiset
