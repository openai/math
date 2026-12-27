module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.ProbTheater
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto.Prompter

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round
open Prob P2 SharedCat

/-- Restriction search estimate from the geometric certificate and the
dyadic Gaussian property. Pointwise (one round); `tendsto_searchErr`
for asymptotic use. -/
theorem search_of_cert {ι : Type} [LinearOrder ι] [Fintype ι] {r : Round ι}
    {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
    [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
    {G : Score X → Score Y} {P : Stage r → ℝ → Y}
    (hr : r.Ok) (hs : r.slack ≤ 1/2)
    (hX : size (⊤:X) = r.W) :
    (hY : size (⊤:Y) = 1) → (hG : Broad G) → (hc : r.Certificate (r.Permit G P)) →
    r.Search G P := fun _ hG hc => by
  -- automatic given Broad
  exact search_of_playlist hr hs hX hG hc (Libretto.produce hr hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round
