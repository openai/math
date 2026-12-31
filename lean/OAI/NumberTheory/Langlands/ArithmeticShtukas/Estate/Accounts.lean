module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Agreement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.MatchesRange

/-!
# Paid payroll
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

def Comfort : Prop :=
  ∀ d hd, (w.Q d hd).LagLodge (b.a d hd)

abbrev Payroll :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll w.D w.R b.galaxy

structure NearAccounts (o : b.Payroll) : Prop where
  fair : o.Fair
  filled : o.Filled
  cash (d hd) : (w.Q d hd).MatchesRange d (w.r d hd) (b.a d hd) o

structure Accounts (o : b.Payroll) : Prop extends b.NearAccounts o where
  coincides : o.Coincides

def Paid : Prop :=
  ∃ o, b.Accounts o

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
