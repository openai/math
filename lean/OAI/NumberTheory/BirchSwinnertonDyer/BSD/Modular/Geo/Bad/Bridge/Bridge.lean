module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Inputs.Apply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Thread.Through

/-!
# Bridge for geometry results

See [Results](../../Results.lean) for the detection and inertia theorems
on clean Kummer classes at each of the three levels.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
open Bad

variable {q : Nat.Primes}

theorem Bad.Bridge.good (s : Stage q) :
    Good q (E.j s.G) := by
  obtain ⟨d⟩ := Thread.inputs s
  exact d.good

theorem Bad.Bridge.geoI (s : Stage q) (hp : ProxInertia (E.j s.I) (E.localGal q s.I)) :
    IGeo (E.j s.G) (E.j s.I) (E.pull s.IG) (E.localGal q s.I) (E.centerDeck s.I) := by
  obtain ⟨d⟩ := Thread.inputs s
  exact d.atI hp

/-- Full level. One Singer element chosen uniformly, independent of
the level away from q. -/
theorem Bad.Bridge.singer_geoF {τ : Gq q} (ht : IsTameGen τ) :
    ∃ N : HQ q, Singer N ∧ ∀ (s : Stage q) (a),
      ProxOuter s.deckF (E.j s.F) (E.localGal q s.F τ) a →
      FGeo s.deckF (E.localGal q s.F τ) a N := by
  obtain ⟨N,hN,h⟩ := Inputs.atF ht
  refine ⟨N,hN,fun s => ?_⟩
  obtain ⟨d⟩ := Thread.inputs s
  exact h s d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
