module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement

/-- Additional supported generators, beyond ordinary supports on the
same axis sets. -/
structure Ink (R : P2.Realization) (z : ℝ) (c : Nat.Primes) where
  gen (n : ℕ) (s : Set (Axis z)) : Set (End (R.Wmod (c.val ^ n)))
  mono {n} : Monotone (gen n)
  reserve {n s x} : x ∈ gen n s →
    x ∈ R.paletteMod _ (insert z (incl z '' s))
  red {m n} (h : m ≤ n) {s x} : x ∈ gen n s →
    R.red (pow_dvd_pow _ h) x ∈ gen m s
  commute {n s t} : Disjoint s t → ∀ x ∈ gen n s, ∀ y ∈ gen n t, Commute x y

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
