module
public import OAI.MathematicalPhysics.VacuumCollapse.VICoreOut
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreWindow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePayoff

/-!
# Persistent row with experimental promises

Core goal as used downstream. Two regularity orders:

* k for baseline row control, including stability arguments;
* j for existence of a high-order vacuum passage at the horizon,
  also setting the scale for experimental law exponents.

In particular we need neither interior-chamber services nor
stability in the high norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false

public section
open SmoothBranching

open Filter SmoothBranching.ADS.Star

local notation "G" => (Set.ofPred (fun z : V 3 => rad z = 1))

/-- There is a row on which, given finitely many labels from
a dense open part of the label sphere, we can make experimental
promises near those labels after thinning. -/
@[expose] def Productive (k j : ℕ) (c₀ : ℝ) : Prop :=
  ∃ (row : Row) (S : Set (V 3)),
    row.Valid k ∧ IsOpen S ∧ G ⊆ closure (G ∩ S) ∧
    ∀ Z : Set (V 3), Z.Finite → Z ⊆ G ∩ S →
      ∃ (row' : Row) (w : Law.Payoff),
        row'.Valid k ∧ row'.sample = row.sample ∧ row'.mass = row.mass ∧
        IsOpen w.safe ∧ Z ⊆ w.safe ∧ w.Prize j c₀ ∧
        ∀ c, row'.reply c → w.Success c ∧ Windowable c j

class Production : Prop where
  exists_row (k : ℕ) : 100 ≤ k → ∃ c₀ > 0, ∀ᶠ j in atTop, Productive k j c₀

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
