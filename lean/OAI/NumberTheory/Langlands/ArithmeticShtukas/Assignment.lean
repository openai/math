module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Port
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure

/-!
# Promo appointments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace County.Port

variable {c : County g K I}

/-- drift offset per appointment -/
abbrev offset (p : c.Port) (i : I) : g.d.Leg → ℝ :=
  c.r i - (p.stop i).l.lag p.d.p

/-- Exact terrain matching, including off-name colors. -/
structure Arrives (p : c.Port) (d : Donor K) {l : g.setup.Scope d.p}
    (b : U.Branch V) (x : Ramp g.clock I) {y} (T : J → Terrain l y) : Prop where
  eligible : c.Eligible U x
  donor : p.d = d
  matches_ae : ∀ᶠ j in V.f,
    g.BankMatches l (p.stop (b.base j)) (x.colors (b.base j)) (T j)

end County.Port

/-- Actual terrains of an exposure. -/
abbrev Config.lagSites (g : Config F) {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} (k : J → s.Packet → ℤ) (y : Ramp g.clock J) :=
  fun j => g.plainLag l (k j ∘ s.pack) (y.colors j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
