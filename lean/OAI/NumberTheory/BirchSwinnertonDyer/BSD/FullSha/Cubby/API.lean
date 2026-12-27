module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Links.PerLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Finale

/-!
# Contact decomposition theorem
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby

open P2 P2.H

theorem links {k : Knob} {s : Stage k} {K₀ K L : Level} {h : K₀ ≤ K}
    {A : Arith} [Shifts A] [P2.H.Good A] (c : Cubby s h) (T : Tape A)
    [T.Good] [T.Detection] (h' : K ≤ L) :
    Nonempty (c.Links T h') := by
  exact c.links_impl T h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby
