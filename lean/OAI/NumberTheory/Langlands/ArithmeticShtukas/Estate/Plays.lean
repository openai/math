module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Issue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pickup

/-!
# Estate issuance criterion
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

structure Plays : Prop where
  trials : b.Trials
  agrees {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) : b.Agrees S hS s
  pickup {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) (d : Donor K) (hd : d.p ∉ S) :
    (w.Q d (at_base hS hd)).Pickup S (w.traffic S s) d
      (w.r d (at_base hS hd)) (w.h S s d (at_base hS hd)) (b.a d (at_base hS hd))
  covered {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) :
    Maker.Covered (w.G S (Stage.last g.N_pos))
  supplies {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (d : Donor K) (hd : d.p ∉ S) :
    Maker.Supplies (w.traffic S (Stage.last g.N_pos)) S b.galaxy.roots
      (b.tips S (Stage.last g.N_pos) d (at_base hS hd))

def Audible : Prop :=
  ∃ S, ∃ hS : g.S₀ ⊆ S, ∃ d : Donor K, ∃ hd : d.p ∉ S,
    ¬ (b.tips S (Stage.last g.N_pos) d (at_base hS hd)).Silent

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
