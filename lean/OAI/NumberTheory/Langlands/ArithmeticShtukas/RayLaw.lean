module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Radiance activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

class RayLaw : Prop where
  regular {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {D : Depot L}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    [HasDonors g K] {q : Fuel}
    {R : RGov g K L} {I : Type} {U : UFrame I} {c : County g K I} :
    D.Law → RUp R q →
    (∀ d : Donor K, d.p ∉ g.S₀ →
      ∃ (Q : Service g.setup L d.p) (h : Q.RHitch R),
      Q.Standing d q ∧ Q.ROvation d h ∧ Q.FaceValue g D) →
    c.OK U → R.Radiant D U c.district
  generic {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {D : Depot L}
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    [HasDonors g K] {q : Fuel}
    (S : Finset Nat.Primes) {s : Stage g.d.N} {G : GGov g L} :
    D.Law → GUp G q s →
    (∀ d : Donor K, d.p ∉ S →
      ∃ (Q : Service g.setup L d.p) (h : Q.GHitch K G s),
      Q.Standing d q ∧ Q.GOvation d S h ∧ Q.FaceValue g D) →
    ∀ {I : Type} (U : UFrame I), G.Radiant D U (g.district s I)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
