module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps

/-!
# Geometry of specializing missions

* Twine: welded ramps
* Redo: infinitesimal repetition after each year
* Exposure: lag after each year of an excursion, with chosen folded ramp
  after branching, only agreeing up to infinitesimal *after the year*

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

variable (b : U.Branch V)

/-- Infinitesimal repetition. -/
structure Redo {Leg : Type} {c : ClockData Leg} (x : Ramp c I) (y : Ramp c J) : Prop where
  shape : x.shape = y.shape
  cols : ∀ a ∈ x.shape, ∀ᶠ i in U.f, Tendsto (y.col a) (b.over i).f (𝓝 (x.col a i))

/-- Welded ramps along a motion after the year. -/
structure Config.Twine (g : Config F) (s : Stage g.d.N) (b : U.Branch V)
    (h : J → s.Packet → TimeGroup K) (x : Ramp g.clock I) (y : Ramp g.clock J) : Prop where
  shape : x.shape = y.shape
  weft : ∀ a ∈ x.shape, g.Weft s b h (x.col a) (y.col a)

variable {b}

namespace Excursion

/-- Folded ramp. -/
abbrev hues (e : Excursion g K s I) (x : Ramp g.clock I) :=
  g.relagRamp s e.pre x

/-- Mission to lagged terrain, pose `y` in folded clocks. -/
structure Exposure (e : Excursion g K s I) (S : Finset Nat.Primes)
    (b : U.Branch V) (k : J → s.Packet → ℤ)
    (x : Ramp g.clock I) (y : Ramp g.clock J) : Prop where
  eligible : e.Eligible S U x
  escapes : ∀ᶠ i in U.f, Lags.Escapes (b.over i) k
  redo : Redo b (e.hues x) y

/-- Specializing motion for the exposure. -/
def drives (e : Excursion g K s I) (b : U.Branch V) (k : J → s.Packet → ℤ) (j : J) :=
  e.roll (b.base j) (k j)

end Excursion

end OAI.NumberTheory.Langlands.ArithmeticShtukas
