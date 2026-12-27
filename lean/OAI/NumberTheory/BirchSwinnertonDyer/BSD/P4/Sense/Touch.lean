module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TouchImpl

/-! # Integral thin and thick leg rules on sensor slots -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (STw p I))} {i j : I}
variable {a b c d : ℝ} {m n : ℕ} {E : Cut Seam}

/-- A thick seam shift dies on the joint leg slot. -/
lemma killed_thick (ne : i ≠ j)
    {hab : a ≤ b} {hcd : c ≤ d} (h : Leg.Thick E a b c d m n)
    (hi : S.Killed ps (legCut i (m • Leg.strip hab)))
    (hj : S.Killed ps (legCut j (n • Leg.strip hcd))) :
    S.Killed ps (edgeCut i j E) := by
  exact Impl.killed_thick ne h hi hj

/-- Thin seam incidence propagates leg condition. -/
lemma killed_thin (ne : i ≠ j)
    {hab : a ≤ b} (hcd : c ≤ d) (h : Leg.Thin E a b c d)
    (hi : S.Killed ps (legCut i (m • Leg.strip hab)))
    (he : S.Killed ps (edgeCut i j E)) :
    S.Killed ps (legCut j (m • Leg.strip hcd)) := by
  exact Impl.killed_thin ne hcd h hi he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
