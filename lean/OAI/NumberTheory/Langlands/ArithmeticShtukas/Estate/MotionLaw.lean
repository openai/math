module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.CapRefund
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Stipend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Guide

/-!
# Motion target APIs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Estate

variable (b : Estate w)

abbrev Print := CapPrint w.D w.R b.galaxy

def Refunds (t : b.Print) : Prop :=
  ∀ d hd, (w.Q d hd).CapRefund d (w.r d hd) (b.a d hd) t

/-- Chamber and wall comparisons to global payroll. -/
structure PayrollLaw : Prop where
  stitch {t : b.Print} : w.Sunny → t.Firm → b.Refunds t → ∃ o, b.NearAccounts o
  horizontal {o : b.Payroll} : w.Sunny → b.Accounts o → o.Horizontal
  velocity {o : b.Payroll} :
    w.Sunny → b.Comfort → b.NearAccounts o → ∀ d hd, o.Limit d hd

/-- Target criteria on top of a sunny street. -/
structure MotionLaw : Prop extends b.PayrollLaw where
  stipend : ∀ (ok : w.Sunny), b.Comfort → ∀ S (hS : g.S₀ ⊆ S) (s) (d : Donor K) (hd : d.p ∉ S),
    (w.Q d (at_base hS hd)).Stipend d ((ok.gen hS s).gOvation d hd).guide (b.a d (at_base hS hd))
  trials : w.Sunny → b.Comfort → b.Steps → b.Trials
  plays : w.Sunny → b.Comfort → b.Paid → b.Trials → b.Ascends → b.Plays

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
