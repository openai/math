module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family

/-!
# Input interface from Tate-normal frames

See [Results](../Results.lean) for the detection and inertia theorems
on clean Kummer classes at each of the three levels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open TCard E

structure GoodCoord (q : Nat.Primes) {L : Type} [CommRing L] [Algebra ℂ L] (J t : L) : Prop where
  projects : Projects t
  gauss : ∀ v : Widget q L, v.Gauss t ↔ v.Gauss J
  infinite : DiskAt (q := q) t none
  cusp : ∀ x : kq q, (atPrime q).δ x = 0 → DiskAt t (some x)

/-- The exact inputs we need on the tower above a Tate-normal curve.
All about elliptic markings in characteristic zero and the map at cusps.
Separate facts used: height properties of the family in characteristic q.
-/
structure Inputs {q : Nat.Primes} (s : Stage q) where
  t : E s.G
  goodG : GoodCoord q (j s.G) t
  goodI : GoodCoord q (j s.I) (pull s.IG t)
  goodF : GoodCoord q (j s.F) (pull s.FG t)
  tower : Tower q (atPrime q).E (atPrime q).T (E s.F)
  coord : pull s.FG t = tower.coord
  galois : ∀ σ, tower.Operator (localGal q s.F σ).toRingHom 1
  deck : ∀ h, tower.Operator (s.deckF h).toAlgHom.toRingHom h
  center : ∃ z, tower.Scaling (centerDeck s.F z).toAlgHom.toRingHom (mult q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
