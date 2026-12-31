module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight

/-!
# Step and ascent predicates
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

abbrev tips (S : Finset Nat.Primes) (s : Stage g.d.N) (d : Donor K) (hd : d.p ∉ g.S₀) :
    Tips w.D (w.G S s) :=
  (w.Q d hd).tips d (w.h S s d hd) (b.a d hd)

def Steps : Prop :=
  ∀ S (hS : g.S₀ ⊆ S) (s : Stage g.d.N) (d : Donor K) (hd : d.p ∉ S),
    (w.Q d (at_base hS hd)).Step d (w.h S s d (at_base hS hd)) (b.a d (at_base hS hd))

def Trials : Prop :=
  ∀ S (hS : g.S₀ ⊆ S) (s : Stage g.d.N) (d : Donor K) (hd : d.p ∉ S),
    (w.Q d (at_base hS hd)).Trial d (w.h S s d (at_base hS hd)) (b.a d (at_base hS hd))

def Agrees (S : Finset Nat.Primes) (hS : g.S₀ ⊆ S) (s : Stage g.d.N) : Prop :=
  ∀ (d : Donor K) (hd : d.p ∉ S) (e : Donor K) (he : e.p ∉ S),
    (b.tips S s d (at_base hS hd)).Same (b.tips S s e (at_base hS he))

def Ascends : Prop :=
  ∀ S hS s hs, b.Agrees S hS s → b.Agrees S hS (s.next hs)

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
