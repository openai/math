module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StairBend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Plunge.Chutes

/-! # Validating the express -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Cart Rise
namespace Tyrol.Dispatch
variable (pact : Dispatch μ c f)

include pact

open Lab Emission

variable [MallKit] [LatchKit] [CanvasLaw] [CastLaw] [BareLaw] [ClapLaw]
variable [SealLaw] [Price.InitialAPI] [BookLaw]

lemma epic : (express c f).EpicRules where
  passport h hn := pact.ferry_fare (trim_raw c _) _ (h.trim_stay pact.ox) hn
  step h hn hn' agree :=
    pact.ferry_step (trim_raw c _) (trim_raw c _) _ (h.shift pact.ox) hn hn' agree
  scan := by
    intro I J U V x d di r e σ n h hn rows
    let q : Plunge μ c f U V x :=
      ⟨pact,d,di,x.trim r,e,σ,n,h.hum pact.ox,hn,rows,h.burst_choir pact.ox hn rows⟩
    exact q.square

lemma valid [Dust.ChartKit] : (express c f).Valid (f.light (dims S)) :=
  ⟨pact.rail,pact.epic,pact.recore⟩

end Tyrol.Dispatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
