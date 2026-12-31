module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Escrow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny

/-!
# Wage attached to an estate payroll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {s : Street g K L}

abbrev wage (e : Estate s) (o : e.Payroll) (c : Multiplier) :
    Wage s.D s.R :=
  ⟨e.galaxy, o, c⟩

def EstateEscrow (s : Street g K L) : Prop :=
  s.Sunny → ∀ {e₀ e : Estate s} {o₀ : e₀.Payroll} {o : e.Payroll} {c₀ c},
    e₀.Comfort → e.Comfort →
    e₀.NearAccounts o₀ → e.NearAccounts o →
    Opposite e₀.galaxy e.galaxy →
    Escrow e (wage e₀ o₀ c₀) (wage e o c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
