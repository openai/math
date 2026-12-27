module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Compact

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding.Itinerary

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open Common TruncPath
open scoped Topology Analytic unitInterval

/-- Given good sheets covering the curve, we can lay out the target path at
arbitrarily fine scale in all sectors despite the safe, compact and size bounds. -/
theorem Desk.layouts (D : Desk) (p : D.Way) (good : Sheet D.XΩ → Prop)
    (cover : ∀ x, ∃ S, good S ∧ ∃ v, S.φ.onPts Ω v = x) :
    ∃ P : Plan D, (∀ i, good (P.sheet i)) ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s, 0 ≤ s → Nonempty (Layout P p c s) := by
  exact Boarding.itinerary cover p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
