module

public import OAI.NumberTheory.BSD.C13.Conserve.Tiles
public import OAI.NumberTheory.BSD.C07.Profile.LayerLaw

public section

namespace OAI.NumberTheory.BSD.C13.Tiles

/-- Partition of log-frequency × phase (possibly with empty cells).
Each event, restricted to the band, is localized near the representative. -/
structure Partition (T : Tiles) (B : Box) (G : PhaseGroup) where
  ev : ∀ n, T.α n → Set (Z G)
  measurableSet (n i) : MeasurableSet (ev n i)
  pairwiseDisjoint (n) : Pairwise fun i j => Disjoint (ev n i) (ev n j)
  cover (n) : ⋃ i, ev n i = Set.univ
  near (n i z) : z ∈ ev n i → z ∈ B.band.zone G → dist z.mark (T.rep n i) ≤ T.tol n

end OAI.NumberTheory.BSD.C13.Tiles
