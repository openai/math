module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix.Partition

/-!
# Radix elimination

As an identity of tensors (small description ≠ efficient computation!):
a tag check (address-based permutation) is realizable in
linear circuit size plus smaller tag checks, with strong bound on the
number of such calls.

Also terminal elimination (no smaller calls) with cost multiplied by
the log-height of the tape array (i.e., number of bits in an address).

For bijective addresses, the top digit partitions the records into
equal bins. Recurse within each bin on the remaining address digits.
Exact elimination uses binary digits and stops at singleton bins.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open Filter

/-- Radix elimination identity. -/
public theorem eventually_radix (t : ℕ) (h : ∃ b : ℕ, t = 2^b) (ht : 2^20 ≤ t) :
    ∃ K C : ℕ, (∃ b : ℕ, K = 2^b) ∧ (∃ b : ℕ, C = 2^b) ∧
    ∀ᶠ g' : ℕ in atTop, (∃ b : ℕ, g' = 2^b) → ∀ g v : ℕ, g = t*g' → g ≤ v →
      ∃ X : TagTape g v × (Fin (256*t * (2^g / 2^g')) → TagTape g' (K*v)) → ℚ,
        Easy (C * 2^g * v) X ∧
        ∀ t : TagTape g v, t.wt = ∑ y, X (t,y) * ∏ i, (y i).wt := by exact Radix.radix_elimination Radix.leaf Radix.partition t h ht

/-- Exact terminal elimination. -/
public theorem easy_tag : ∃ C : ℕ, ∀ g v : ℕ, 1 ≤ g → g ≤ v →
    Easy (C * 2^g * v * g) (TagTape.wt (g := g) (w := v)) := by exact Radix.exact_elimination

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
