module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.Cab
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Express

/-!
# Sunny transit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Street.Sunny

variable (h : w.Sunny)
include h

lemma daytrip : w.R.Daytrip w.D w.q := ⟨h.drive, h.law, h.rRad⟩

lemma express {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) :
    (w.traffic S s).Express w.D w.q S where
  toOpen := (h.gen hS s).air
  rush := h.rush hS s
  drive := h.drive
  law := h.law
  daytrip := h.daytrip
  gUp := (h.gen hS s).gUp
  gRad := (h.gen hS s).gRad

end Street.Sunny
end OAI.NumberTheory.Langlands.ArithmeticShtukas
