module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Balance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Morning

/-!
# Inputs for the WT pose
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
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}


/-- Sunset fits above horizon. -/
def Horizon {p : Nat.Primes} {o : g.setup.Scope p} (s : Sunset o) : Prop :=
  ∀ l f : Fold g.d.Leg, (∀ i, 0 ≤ l.turn i) → s.Fits (g.ripple o l f)

/-- Low credentials at a donor. -/
structure Daystar (b : s.Tables) (border : Legend.Patch Q.scope)
    (f : Q.film.Fountain D) (a : Ticket Q.scope → Q.film.Tariff D) : Prop where
  ready : b.Ready border
  subscribe : b.Subscribe
  horizon : Horizon s
  sells : Sells b f a
  theta : Q.scope.theta = g.frob d.F

variable {o : Seal.Mode} {Ξ : Galaxy g K}

/-- Driver target for matching WT wages at any donor. -/
def Provides (hd : d.p ∉ g.S₀)
    (r : Q.RHitch R) (turns : States Q.scope roots)
    (put : (Ξ.orbit d hd).V →ₗ[ℂ] turns.orbit.V)
    (a : Ticket Q.scope → Q.film.Tariff D) : Prop :=
  Ready hd (fun t : CapPrint D R Ξ =>
    Exact t r hd (fun k z => Returns turns k (put z)) a)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
