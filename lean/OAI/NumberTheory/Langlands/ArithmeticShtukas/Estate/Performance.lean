module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts

/-!
# Estate ready to play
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

namespace Estate

variable (b : Estate w)

structure Performance (o : b.Payroll) : Prop extends b.NearAccounts o where
  sunny : w.Sunny
  comfort : b.Comfort
  trials : b.Trials
  horizontal : o.Horizontal

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
