module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Smoke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Spark

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
open Filter

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}

/-- Simultaneous finite-place test, after choosing high soundings.
No input of fullness at any prime, nor of archimedean acyclicity. -/
theorem smoke {b : ∀ p : Nat.Primes, Module.Basis ι ℚ_[p] (Y.tangent p)}
    (flow : Y.obj.Flow) (t : Q.Tuned b) :
    ∀ᶠ s in atTop, ∀ S (h : Q.Call s S) (k : h.Load), Smoke b h k := by
  exact BSD.P4.Tilt.spark flow t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
