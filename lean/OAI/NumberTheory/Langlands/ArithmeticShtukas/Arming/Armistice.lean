module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.BrakeHigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Golden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.Money
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Tranquil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming.Crucible
import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Florist
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Light.Sound

/-!
# Armistice

From equity to peace, applying the contraction argument at one
agenda chosen to work at all constant durations.

This file uses low law and estate credentials as parameters;
activated in `../HalfDay/ClaimClosure`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Tempest VHS Mountain Sleeve

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I : Type} {U : UFrame I}

private lemma paid {x : Estate W.street} {d hd ha}
    (inc : c.ShiftPay x d hd ha) (cap : c.Capsule) :
    StandingPay c (c.gratuity x d hd ha) :=
  ⟨inc.gratuity_pays, inc.gratuity_replays cap, inc.resizes⟩

variable [MoneyKit] [Price.InitialAPI]
variable (law : BronzeLaw) (brake : Kerf.BrakeHigh)

namespace Itinerary

variable {d : Itinerary c U} (a : d.Armed)
include brake a

private lemma active (ι : Bool) (f : ℂ →L[ℝ] ℝ) : (d.plaque ι f).Active := by
  let b := d.plaque ι f
  have brakes := fun ζ (su : (d.axis (!ι)).face.supports ζ) =>
    brake (d.drum ι ζ) d.i f (a.toStanding.offer ι su) a.stem
  have base := a.toStanding.rates d.rig ι f
  have side := a.toStanding.rates d.rig (!ι) f
  exact {
    rig := a.rig
    slots := d.slots d.rig ι f
    base := base
    side := side
    quiet v := by
      have h := (brakes _ v.1.2.width.supports).fleeting v rfl
      exact h
    offers := a.offers ι f
    fuel := a.fuel ι f
    guard τ _ pos := by
      have cash : (b.jaw τ).Cash := {
        charge := side.charge
        transfer := side.widens
      }
      have h := (brakes _ (b.o.Y.supports (-τ.label))).guard
        d.P τ.a τ.mask a.pot.floats a.pot.rings pos cash
      exact h
  }

end Itinerary

include law brake

public theorem armistice
    (pos : 0 < g.clock.totalDim)
    (he : W.Executed) (ill : Illumination W)
    {x : Estate W.street} (gen : x.Generous) (gold : x.Golden) :
    x.Tranquil := by
  intro S h hs c cap d hd ha e he' hb eqt b short
  have tim := (he.standing d hd).tempo
  have stem := florist_stem (he.gUp cap.covers (h.next hs)).charter short tim
  have works := Stem.works false stem
  let i := florist b (W.G S (h.next hs)) Rush.tempo
  have := Here.ci stem
  refine ⟨b.union, _, _, i.stop b.union, works, ?_⟩
  have light := ill S h hs c cap
  have B := gen S h hs c cap light.sound d hd ha
  have C := gen S h hs c cap light.sound e he' hb
  obtain ⟨P, pot⟩ := gold S h hs c cap light d e hd he' ha hb B C b short
  intro w ν
  let ask : Itinerary c Rush.frame :=
    ⟨c.gratuity x d hd ha, c.gratuity x e he' hb, b, i, P, ν⟩
  have a : ask.Armed := {
    capsule := cap
    moorage := pot.moorage
    sound := light.sound
    short := short
    stem := stem
    B := paid B cap
    C := paid C cap
    equity := eqt
    pot := pot
    pos := pos
  }
  have answer := Itinerary.settle ask.rig law a.toStanding (Itinerary.active brake a) w
  exact answer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming
