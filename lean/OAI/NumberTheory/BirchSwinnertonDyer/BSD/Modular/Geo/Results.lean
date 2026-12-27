module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Bridge.Bridge

/-!
# Geometric input for good and bad modular levels

At the prime q, a `Stage` has spherical, upper Iwahori and full
first principal congruence levels. These theorems test clean Kummer
classes of exponent prime to q at vertices above the Gauss valuation of j.

* At spherical level, `Stage.good` says that a vertex is determined by
  its kernel. If such a class vanishes in the completed field at every
  vertex, it vanishes globally.
* At Iwahori level, `Stage.geoI` assumes inertia fixes each vertex and
  acts trivially on its residue. Applying an inertia difference to
  a class then gives a class fixed by all inertia.
* At full level, `Bad.singer_geoF` chooses one Singer element uniformly
  in the level away from q. Under the proximity hypothesis, a class
  fixed by the upper unipotents is killed by the square of `diamond`,
  the product of two differences between tame inertia and diagonal
  deck actions.

The [marking hypotheses](Bad/Inputs.lean) let us recognize disks and annuli
by computing stabilizers of individual points. [Patching](Patching.lean)
turns these chart calculations into tests on Kummer classes.
[Targets](Bad/Targets.lean) also states the Frobenius and lifting results
at Iwahori level and the two averaging identities at full level.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
open Bad

variable {q : Nat.Primes}

theorem Stage.good (s : Stage q) :
    Good q (E.j s.G) := by
  exact Bad.Bridge.good s

theorem Stage.geoI (s : Stage q) (hp : ProxInertia (E.j s.I) (E.localGal q s.I)) :
    IGeo (E.j s.G) (E.j s.I) (E.pull s.IG) (E.localGal q s.I) (E.centerDeck s.I) := by
  exact Bad.Bridge.geoI s hp

/-- Full level. One Singer element chosen uniformly, independent of
the level away from q. -/
theorem Bad.singer_geoF {τ : Gq q} (ht : IsTameGen τ) :
    ∃ N : HQ q, Singer N ∧ ∀ (s : Stage q) (a),
      ProxOuter s.deckF (E.j s.F) (E.localGal q s.F τ) a →
      FGeo s.deckF (E.localGal q s.F τ) a N := by
  exact Bad.Bridge.singer_geoF ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
