module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Shoal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.CapRefund

/-!
# Return to ticket lag
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic

variable [Serre.Available.{0}] {D : Depot L}
section
variable {p : Nat.Primes} {o : g.setup.Scope p} {roots : g.setup.Emb → Fin g.n → ℂˣ}
variable [BM (Space o.ground.k)] [Biv (Space o.ground.k)]
variable [Good (pt o.ground.k)]
variable [MarkActionLaws p o.ground.k g.n g.setup.Emb]
variable [Crossing p o.ground.k g.n g.setup.Emb]

abbrev Returns (turns : States o roots) (k : g.d.High → ℤ) (z) (v : Ticket o) :=
  ∃ e, clew turns (g.d.highFold k) z = MarkCH.transfer (o.setting Unit).wtRep e v
end

variable [BM (Space Q.scope.ground.k)]
variable {Ξ : Galaxy g K}

abbrev RClaim (r : Q.RHitch R) (a : Q.film.Tariff D)
    (p : AbsPlan g K) (m : Multiplier)
    (c : Face) (i : R.Pad mainU) (k : g.d.High → ℤ) (Y : Col → g.clock.Color) :=
  p.vista.factor d k •
    Q.rClaim r a (fun _ => m) c c (fun _ => g.plainLag Q.scope k Y) i

def Exact (t : CapPrint D R Ξ)
    (r : Q.RHitch R) (hd : d.p ∉ g.S₀)
    (due : (g.d.High → ℤ) → (Ξ.orbit d hd).V → Ticket Q.scope → Prop)
    (a : Ticket Q.scope → Q.film.Tariff D) : Prop :=
  ∀ {p k n x i}, AbsPlan.Shows p d k → R.Salaried p n x i →
    ∀ m {Y}, FoldView d k x Y → (∀ z ∈ x.shape, g.d.Range g.clock d.P (Y z)) →
    ∀ {z v}, due k z v →
    t.stamp p.vista d hd (g.d.highFold k) m x i z =
      RClaim r (a v) p m x.shape i k Y

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
