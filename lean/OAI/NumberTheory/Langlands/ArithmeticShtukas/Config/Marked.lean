module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CyclesAt
public import OAI.NumberTheory.Langlands.FieldMotionGroups

/-!
# Lift predicate used at the end of the trace argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Config

/-- Reached by a donor with matching roots. -/
def Marked (g : Config F) (S : Finset Nat.Primes)
    (roots : Donor K → g.Emb → Fin g.n → ℂˣ)
    (R : Multiset ℂ) (f : ZF K g.ι) : Prop :=
  ∃ d : Donor K, d.p ∉ S ∧
    ZF.subtype K g.ι f = d.F ^ g.cyclesAt d g.σ₀ ∧
    R = Finset.univ.val.map (fun j => (roots d g.σ₀ j : ℂ))

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
