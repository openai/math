module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Zebra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.SunExpress
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance.PerfResilient
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Express.Momentum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.MotorDriven
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Zebra.ZebraTrace

/-!
# Playing the performance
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

variable {b} [MotionKit] {S : Finset Nat.Primes} {s : Stage g.d.N}
    {o : b.Payroll}

namespace Performance

variable (p : b.Performance o)
include p

variable [HasDonors g K]

lemma plays (z : b.Zebra) (a : b.Ascends) : b.Plays where
  trials := p.trials
  agrees := z.agrees a
  pickup := z.pickup
  covered hS := Maker.covered p.sunny.law.toBasicLaw
    (p.sunny.rush hS (Stage.last g.N_pos) mainU).toNoon
  supplies hS d hd t c := by
    have e := p.sunny.express hS (Stage.last g.N_pos)
    have r := p.resilient hS (Stage.last g.N_pos) d hd
    exact ⟨_, t.motor_driven e.toTransit (e.gRad mainU),
      (r.through t.short t.full _).isCharge,
      e.momentum r StandardLaw.main_valid.ci t.short t.full c,
      z.block a hS d hd t.short t.full _⟩

end Performance
end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
