module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Open.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance

/-!
# Sunny street
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

namespace Street

variable (w : Street g K L)

structure Generic (S : Finset Nat.Primes) (hS : g.S₀ ⊆ S) (s : Stage g.d.N) : Prop where
  gUp : GUp (w.G S s) w.q s
  gRad {I : Type} (U : UFrame I) : (w.G S s).Radiant w.D U (g.district s I)
  air : (w.traffic S s).Open S
  gOvation (d : Donor K) (hd : d.p ∉ S) :
    (w.Q d (at_base hS hd)).GOvation d S (w.h S s d (at_base hS hd))
  relay (d : Donor K) (hd : d.p ∉ S) :
    (w.Q d (at_base hS hd)).Relay d (w.traffic S s) S
      (w.r d (at_base hS hd)) (w.h S s d (at_base hS hd))

structure Sunny : Prop where
  theta (d hd) : (w.Q d hd).scope.theta = g.frob d.F
  law : w.D.Law
  plus : w.D.Plus
  rUp : RUp w.R w.q
  rRad {I : Type} {U : UFrame I} {c : County g K I} :
    c.OK U → w.R.Radiant w.D U c.district
  rOvation (d hd) : (w.Q d hd).ROvation d (w.r d hd)
  gen {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) : w.Generic S hS s

end Street
end OAI.NumberTheory.Langlands.ArithmeticShtukas
