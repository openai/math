module

public import OAI.NumberTheory.BSD.LogPrime

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.BSD

/-- PNT on translates in log coordinates, with log-prime mass. -/
class WindowPNT : Prop where
  mass (u v : ℝ) :
    Tendsto (fun Y : ℝ => ∑ p ∈ primesOC (Y+u) (Y+v), primeMass p)
      atTop (𝓝 (max (v-u) 0))

end OAI.NumberTheory.BSD
