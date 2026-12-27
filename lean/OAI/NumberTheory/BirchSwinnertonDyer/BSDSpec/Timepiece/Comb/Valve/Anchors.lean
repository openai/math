module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.ValveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Enamel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Valve.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Upper

/-!
# The unique tilt reading

Discharge the inputs from recognition and ramification theory.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Valve

open BSD BSD.P3 BSD.P3.Timepiece
open Cyc WeilGroup Hub

variable {p : Nat.Primes}

private theorem flight {H K : Level p} {ψ : J p → ZMod p} {b : ℕ}
    (w : Wild H K ψ b) : Flight H K ψ b :=
  ⟨w, w.step, w.rel_eq, w.not_dvd⟩

private theorem ramified : Ramified p where
  exists_flight H B ne := by
    obtain ⟨K, ψ, w⟩ := wild_exists H B ne
    exact ⟨_, _, flight w⟩
  restrict w v lt := flight (Wild.restrict v.wild w.wild lt)
  lower {H K σ b} h s g l := by
    by_cases d : rel H K = p
    · obtain ⟨c, ψ, w, _⟩ := wild_step h d
      cases lower_unique l (w.lower s g)
      exact .inl ⟨ψ, flight w⟩
    · exact .inr ⟨d, lower_unique l (Hub.tame h d s g)⟩

public theorem anchors {A : Type*} [Ring A] [Nontrivial A] [CharP A p]
    {G : Grid A} (V : Valve (enamel p) G) : V.Anchors :=
  assemble ramified (BSD.P3.Timepiece.Recognition.recognizes p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Valve
