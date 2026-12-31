module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.SR.Booked
public import OAI.NumberTheory.Langlands.BlochKato.SR.Stock

/-!
# Pressure arena target
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}


structure Arena.Show (A : Arena T) (C : ℝ) : Prop where
  stable : A.Stable
  capital : A.Capital
  listens : A.Listens
  prices : A.toVenue.Prices
  broadcast : A.Broadcast
  funded : ∃ F, A.Stock F C

/-- For any Screen and booked venue, we can mount a pressure show.
The stock cap is common in the screen. -/
def Orchestra : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} (T : Screen B S),
    ∃ C, ∀ V : Venue T, V.Booked → ∃ A : Arena T, A.toVenue = V ∧ A.Show C

end OAI.NumberTheory.Langlands.BlochKato.SR
