module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Generous
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.PromoStationPlate
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Earth

/-!
# Era title to wages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable {c : Cumulus W S h hs} {x : Estate W.street} {d : Donor W.T.K}
variable {hd : d.p ∉ g.S₀} {ha : d.p ∉ S}

/-- From authoritative actual booth wages, Era-replayed wages through a capsule. -/
theorem Capsule.shiftPay [Vice.PayLaw] [Vice.ResizeLaw] [BareLaw]
    (hc : c.Capsule) (sound : c.v.Sound)
    (tempo : Rush.tempo.Valid) (hp : (W.act d hd).Polished)
    {q : Fuel} (dim : q.d = g.clock.totalDim)
    (warm : ((W.act d hd).plate hp W.shop (W.scope d hd)).Warm q)
    (lodge : (W.Q d hd).CoastLodge g (x.a d hd))
    (resize : (W.widePort d hd).CoastResize g .direct (x.a d hd)) :
    c.ShiftPay x d hd ha :=
  Service.Reader.onDuty
    (bareLaw _ _)
    (warm.funded dim tempo)
    lodge resize
    (hc.live d hd ha)
    ⟨(W.act d hd).grows hp W.shop (W.scope d hd), hc.grows, hc.step d hd ha⟩
    sound

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
