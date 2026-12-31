module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Billed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Gains
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Licensed

/-!
Sunny streets film editions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Evaluators K] [Serre.Available.{0}]

variable (w : Street g K L)
variable {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S)
variable (d : Donor K) (hd : d.p ∉ S)

variable [Lab.BookLaw] [Theme.GrowLaw] [CableKit]

theorem filmed_sunny (sun : w.Sunny)
    {a} (fees : (w.Q d (at_base hS hd)).LagLodge (D := w.D) a)
    {t : Maker (w.G S (loose g))} {η}
    (leg : t.Legitimate w.D (w.traffic S (loose g)) η)
    (c : Multiplier) :
    Billed d (w.Q d _) (w.h S (loose g) d (at_base hS hd)) a t.p c (w.traffic S (loose g))
      (t.edition w.D η d _ (w.h S (loose g) d (at_base hS hd)) a c) :=
  let day := sun.gen hS (loose g)
  filmed_edition c sun.law.toBasicLaw day.gUp (licensed (day.gRad _)) day.air
    (paysOff sun.law hd (day.gOvation d hd) fees) leg

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
