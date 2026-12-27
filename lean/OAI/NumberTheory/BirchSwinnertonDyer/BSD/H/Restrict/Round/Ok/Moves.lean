module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok.Stunts.Stunts

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok
open Prob SharedCat P2 Primary

variable {ι : Type} [Fintype ι] {r : Round ι}
variable {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {G : Score X → Score Y}

/-- Exponential tilt estimates per witness. -/
theorem tails (hr : r.Ok) (s : Stage r)
    (hX : size (⊤:X) = r.W) (hG : Broad G) :
    s.Tails G := by
  exact Stunts.tails hr s hX hG

/-- One-bin bound by the max invariant. -/
theorem bin_mass {I : Ink ι} {g : Layout I X}
    (hr : r.Ok) (s : Stage r)
    (hX : size (⊤:X) = r.W) (hG : Broad G)
    (hg : g.Good r.W) (b : r.Bin) (x : ℝ)
    (a : r.Cell → Blob I) (ha : ∀ c, s.Shape (a c))
    (ht : ∀ c d, (a c).tint = (a d).tint)
    (hp : ∀ c d, (a c).paint = (a d).paint)
    (hx : ∀ c, (a c).B.x = x + s.ℓ * r.center b c)
    {z : ℝ} (hz : |z| ≤ Real.log r.L) :
    size (⨆ c, s.hi G (g.simplex (a c)) z) ≤ Real.exp (-z) * (1 + r.ε) * s.purse := by
  exact Stunts.bin_mass hr s hX hG hg b x a ha ht hp hx hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok
