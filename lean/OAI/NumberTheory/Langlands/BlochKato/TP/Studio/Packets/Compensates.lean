module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
public import OAI.NumberTheory.Langlands.Gal

/-!
# Special compensation for discriminant −3 colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Packets

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  [MeasurableSpace G] [BorelSpace G]

/-- Single-color compensation shorter than log 3 on a quotient
factorable through the action on third roots of unity. -/
def Compensates (P : Packets G) : Prop :=
  ∀ K : OpenNormalSubgroup G,
    (∀ g, (∀ z : AlgClosure ℚ, z^3 = 1 → GalCompact.gal G g z = z) → g ∈ K) →
    ∀ g, P.Hinge K g (Real.log 3)

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
