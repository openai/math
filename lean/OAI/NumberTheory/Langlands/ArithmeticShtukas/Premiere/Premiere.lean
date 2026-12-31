module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Edition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

/-!
# Issuing a triple on a street

Payload used at the last step of our determinant construction.
For the specification of the street,
tariffs and more see the full Offering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission _root_.CategoryTheory DG

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

/-- Choices for issuing. -/
structure Premiere (w : Street g K L) where
  S : Finset Nat.Primes
  hS : g.S₀ ⊆ S
  d : Donor K
  hd : d.p ∉ S
  split : g.SplitAt d
  m : Maker (w.G S (Stage.last g.N_pos))
  η : (g.d.High → TimeGroup K) → (m.C w.D ⟶ m.C w.D)
  legit : m.Legitimate w.D (w.traffic S (Stage.last g.N_pos)) η
  c : Multiplier

namespace Premiere

variable {w : Street g K L} (p : Premiere w)

lemma good : p.d.p ∉ g.S₀ := at_base p.hS p.hd

def triple (x : Estate w) : Triple (ZF K g.ι) g.n :=
  p.m.edition w.D p.η p.d _ (w.h p.S _ p.d p.good) (x.a p.d p.good) p.c

end Premiere
end OAI.NumberTheory.Langlands.ArithmeticShtukas
