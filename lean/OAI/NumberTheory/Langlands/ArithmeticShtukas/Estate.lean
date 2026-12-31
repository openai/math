module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Estate — global tariff and galaxy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

structure Estate (w : Street g K L) where
  galaxy : Galaxy g K
  a (d : Donor K) (hd : d.p ∉ g.S₀) : (w.Q d hd).film.Tariff w.D

end OAI.NumberTheory.Langlands.ArithmeticShtukas
