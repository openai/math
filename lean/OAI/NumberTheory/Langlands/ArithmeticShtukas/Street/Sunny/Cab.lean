module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors

/-!
# Driving credentials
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
variable {I : Type}

namespace Street.Sunny

variable (h : w.Sunny)
include h

lemma drive : w.R.Drive w.D w.q where
  toRUp := h.rUp
  rush ok :=
    ⟨(h.rRad ok).matinee h.law.toBasicLaw (h.rUp.noon ok), h.law.toBasicLaw, h.plus⟩

lemma rush {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) (U : UFrame I) :
    (w.G S s).RushHour w.D U w.q (g.district s I) :=
  ⟨((h.gen hS s).gRad U).matinee h.law.toBasicLaw ((h.gen hS s).gUp.noon U),
   h.law.toBasicLaw, h.plus⟩

end Street.Sunny
end OAI.NumberTheory.Langlands.ArithmeticShtukas
