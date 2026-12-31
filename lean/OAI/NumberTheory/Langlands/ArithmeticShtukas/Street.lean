module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Hook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
# Street — global horizontal data (no salary)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable (g K L) in
structure Street where
  D : Depot L
  q : Fuel
  R : RGov g K L
  G (S : Finset Nat.Primes) (s : Stage g.d.N) : GGov g L
  traffic (S : Finset Nat.Primes) (s : Stage g.d.N) : Traffic R (G S s) s
  Q (d : Donor K) (hd : d.p ∉ g.S₀) : Service g.setup L d.p
  r (d : Donor K) (hd : d.p ∉ g.S₀) : (Q d hd).RHitch R
  h (S : Finset Nat.Primes) (s : Stage g.d.N) (d : Donor K) (hd : d.p ∉ g.S₀) :
    (Q d hd).GHitch K (G S s) s

omit [Serre.Available] in
lemma at_base {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S)
    {d : Donor K} (hd : d.p ∉ S) : d.p ∉ g.S₀ :=
  fun v => hd (hS v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
