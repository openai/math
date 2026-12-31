module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StairScan

/-! # Snow-stair transports -/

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

variable {x : Rise l y I} {d d' : Deck U} {r r' : x.Forms t}
variable {e : Bool} {n n' : x.Pages m}
variable (rd : x.RawD s r) (rd' : x.RawD s r') (σ : x.Orbit)

lemma ferry_fare (h : x.Stay t f d r) (hn : x.PageOK m e d n) :
    Fare (center (rd.summit c U f (x.ep e σ))) (x.theater c.mood.polished s U f n)
      (rd.ferry c U f e σ n) := by
  obtain ⟨_,w⟩ := FerryLaw.travels pact.ferry h σ hn
  exact w.fare

lemma ferry_step (h : x.Shift t f d r d' r')
    (hn : x.PageOK m e d n) (hn' : x.PageOK m e d' n')
    (agree : Theme.Agree (x.deck d) n n') :
    rd.liftUp rd' c U f (x.ep e σ) ≫ rd'.ferry c U f e σ n' =
      rd.ferry c U f e σ n ≫
        (depot B).incl (x.burst U) (x.burstYears c.mood.polished s) f n n' :=
  pact.wind (σ := σ) h.src h.tgt h.sub h.agree hn hn' agree
    (pact.climbs rd rd' h)
    (a := rd.liftUp rd' c U f (x.ep e σ))
    (pact.climb rd rd' h (x.ep e σ)).direct

end Tyrol.Dispatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
