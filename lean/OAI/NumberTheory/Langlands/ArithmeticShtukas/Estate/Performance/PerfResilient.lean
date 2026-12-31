module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips.Resilient
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.ResilientProof

/-!
# Performance persistence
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

open scoped MotionKit

variable {b} [MotionKit] {S : Finset Nat.Primes} {s : Stage g.d.N}
    {o : b.Payroll}

namespace Performance

variable (p : b.Performance o)
include p

lemma resilient (hS : g.S₀ ⊆ S) (s) (d : Donor K) (hd : d.p ∉ S) :
    (b.tips S s d (at_base hS hd)).Resilient :=
  ((p.sunny.gen hS s).gOvation d hd).resilient (p.comfort d _) hd p.sunny.law

end Performance
end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
