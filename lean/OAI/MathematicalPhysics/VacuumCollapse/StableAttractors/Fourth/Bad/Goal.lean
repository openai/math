module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings

/-!
# Support goals for near-bend reduction

See `Reduction.goal` (EBad.5 bend application).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

variable [Epoch]

/-- The input support is macroscopically separated from the axis
on the target wedge (a little beyond the output wedge). -/
def MacroStart (S : ℋ (Set (X 4))) : Prop :=
  ∀ p : ℋ (X 4), Ev (p ∈ S ∩ Ep.wedge 43) →
    ∃ δ : ℋ ℝ, Room δ ∧ Ev (Metric.closedBall p δ ⊆ Ep.Wpunct 46)

/-- Permission for the clear output in a special (macroscopic) erasure.
Allows following a hit ruling from input points (along its halo in a
buffered wedge); also allows points power-close to the input slightly
earlier, under the same hitting and segment conditions. -/
structure Admits (S G : ℋ (Set (X 4))) : Prop where
  input : Ev (S ∩ Ep.wedge 43 ⊆ G)
  follow (p q : ℋ (X 4)) (l : ℋ Ruling) :
    Ev (p ∈ S ∩ Ep.wedge 43) → Ev (q ∈ Ep.wedge 43) →
    Ev (l ∈ Region.interior.rulings) →
    Touch p (l.pt (p 0)) → Touch q (l.pt (q 0)) →
    (Ev (p 0 ≤ q 0) ∨ Touch p q) →
    Ev (∀ t ∈ uIcc (p 0) (q 0), t ∈ l.times ∧ l.pt t ∈ Ep.wedge 46) →
    Ev (q ∈ G)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
