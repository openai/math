module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Calendar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Entitlement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Reefing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Chandler.Crosswind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Fire
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clinical

/-!
# Ketch single-donor comparison activation

Via entitlement and cabinet credentials. Splits off the illumination
condition for capsule output; thus Steps does not require polar light.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes}

open Ketch

open Supply Emission

variable [RankQuotients.{0}] [W.Reception] [W.Installed] [W.T.SecantLaws]

namespace Ketch.Chandler

variable [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (s : Stage g.d.N)

lemma trades : c.Trades s h := by
  constructor
  intro I J U V t good e
  rw [whisk_rx]
  exact Eventually.of_forall fun i =>
    W.lag_trial c.d c.away S h s t good i e (c.mark h (c.relay t) e)
      (fun _ => rfl) (fun _ => rfl)

end Ketch.Chandler

namespace Estate

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]
variable [W.Equipped] [W.T.ProductLaws]

omit [RankQuotients] [W.Installed] [W.T.SecantLaws] in
variable [(W.T.levelLock S).CanFold] in
theorem Entitled.packs {x : Estate W.street} (e : x.Entitled)
    (ss : g.S₀ ⊆ S) (lic : W.Seal) (sun : W.street.Sunny) (cash : x.Comfort)
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (hp : (W.act d hd).Polished) (ha : d.p ∉ S) :
    (x.chandler d hd hp).Packed ha where
  holder := e S ss d hd hp ha
  rides s :=
    (x.chandler d hd hp).ready S s ((x.chandler d hd hp).banked s lic ss ha)
      sun.law ((sun.gen ss s).gOvation d ha) (cash d hd) ha
  coach s := coach_lamp W S s (sun.gen ss s).gUp ((W.gsilk S s).keyed _)

/-- Single-donor journeys, via entitlement and raw balances.
Uses annular comparison through the entitlement hypothesis. -/
public theorem Entitled.journey
    [BareLaw] [TicketKit]
    [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]
    {x : Estate W.street} (e : x.Entitled)
    (fold : ∀ S, g.S₀ ⊆ S → (W.T.levelLock S).CanFold)
    (lic : W.Seal) (sun : W.street.Sunny) (cash : x.Comfort) :
    x.Steps ∧ (PoleLit W → x.Course) := by
  constructor
  · intro S ss s d ha
    let hd := at_base ss ha
    let hp : (W.act d hd).Polished :=
      ⟨(W.bright d hd).full, (W.fit d.p d.eval).back⟩
    let := fold S ss
    have b := e.packs ss lic sun cash d hd hp ha
    intro I U
    exact Sleigh.step (U := U) (b.rides s)
      (((x.chandler d hd hp).trades ha s).pairs (b.coach_quota s))
  · intro pole S ss d hd hp ha
    let := fold S ss
    have b := e.packs ss lic sun cash d hd hp ha
    exact ⟨b.rides, fun _ _ c a => a.trips _ ha b (pole _ _ _ c a)⟩

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
