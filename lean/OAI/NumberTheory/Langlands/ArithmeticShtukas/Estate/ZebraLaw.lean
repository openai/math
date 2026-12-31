module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Zebra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance.ZebraPlays
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Stipend.Trial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightStand

/-!
# Reduction to the two comparisons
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

open scoped MotionKit

variable [MotionKit] [HasDonors g K]

lemma via_zebra (p : b.PayrollLaw) (z : ∀ o, b.Performance o → b.Zebra) :
    b.MotionLaw where
  toPayrollLaw := p
  stipend ok l _ hS s d hd := ((ok.gen hS s).gOvation d hd).stipend (l d _) hd
  trials ok l step S hS s d hd :=
    Service.Stipend.trial (((ok.gen hS s).gOvation d hd).stipend (l d _) hd) ok.law
      (step S hS s d hd)
  plays ok l paid trials asc := by
    obtain ⟨o, a⟩ := paid
    have perf : b.Performance o := ⟨a.toNearAccounts, ok, l, trials, p.horizontal ok a⟩
    exact perf.plays (z o perf) asc

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
