module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CyclesAt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DetOrbit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp

/-!
# Block trace identity

On any block the sum over its legs of the translated measurements,
moving that leg by Frobenius to a whole number of laps and weighting
with amplitude, equals the root power sum times the measurement.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (g) (roots : Donor K → g.Emb → Fin g.n → ℂˣ)

def Config.powerSum (d : Donor K) (b : g.d.Block) (a : ℤ) : ℂ :=
  ∑ j : Fin g.n, (g.d.root (roots d) b j : ℂ) ^ a

def Config.twitch (d : Donor K) (i : g.d.High) (a : ℤ) :=
  d.frobs (g.turnsAt d (Pi.single i a))

def BlockIdentity (g : Config F) (S : Finset Nat.Primes)
    (roots : Donor K → g.Emb → Fin g.n → ℂˣ)
    {X : Type*} (y : X → ℂ) (act : X → (g.d.High → TimeGroup K) → X) : Prop :=
  ∀ d : Donor K, d.p ∉ S → ∀ x b a,
    ∑ i : Fin g.n,
      (let h := g.twitch d (g.d.pos (b, i)) a
       g.amp (g.highLag h) * y (act x h)) =
      g.powerSum roots d b a * y x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
