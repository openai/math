module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Iron

/-!
# Packages over all primes
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

abbrev Systems : Type _ := ∀ p : Nat.Primes, ∀ j : ℕ, PPSystem (R.Wmod (p.val ^ j))

/-- A package of finite coefficient PP systems and a set of rational words. -/
abbrev Pack := Systems R × Set (Word R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
