module

public import OAI.NumberTheory.Langlands.BlochKato.Tank
public import OAI.NumberTheory.Langlands.RepEmbed

/-!
# Tanks shaped by isometric inclusion into an enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN

namespace Remote.Tank

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {R : Remote B X} {i : Bool}

/-- Includes the geometry by a heat-preserving embedding; returns
by metric projection; enlarged space also equipped for replication. -/
structure Embedded (V : R.Tank i) : Prop where
  swap (p) : Swap (V.big p)
  shaped (p) : ∃ e : (R.H i p).Embed (V.big p),
    (∀ A t, e (anchor _ A t) = anchor _ A t) ∧
    (∀ A x, V.inlay p (A := A) x = e x) ∧
    (∀ A x, V.project p (A := A) x = e.project x)

end Remote.Tank

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Surface (C.G k)} {ℓ : Nat.Primes}

/-- Budgeted tank availability. -/
def Tanks (E : Engine B) (D : ℕ → C.Encoder ℓ) (r : ℕ → ℝ) : Prop :=
  0 < k → ∀ L : ℝ, 0 < L → ∀ i, ∃ T : ℝ, 0 < T ∧
    T * (1 + ∑ᶠ p : B.Bad, logPrime p.val) ≤ L ∧
    ∃ V : E.remote.Tank i, V.Stocked ℓ.val k T ∧ E.Refuels D r L V ∧ V.Embedded

end Engine


end OAI.NumberTheory.Langlands.BlochKato
