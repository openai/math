module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Generous
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Park
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.BasculeActual
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Loaded
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.ShiftPay.Go
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.HorizontalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.NotchClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseHarbor

/-!
# Bascule activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}

variable {c : Cumulus W S h hs} {x : Estate W.street} {d : Donor W.T.K}
variable {hd : d.p ∉ g.S₀} {ha : d.p ∉ S}

open scoped MotionKit

theorem ShiftPay.bascule
    (pay : c.ShiftPay x d hd ha) (hp : (W.act d hd).Polished) :
    Service.Reader.Bascule (G := W.G S (h.next hs))
      ((W.act d hd).plate hp W.shop (W.scope d hd)) c.drawer (c.reader d hd ha)
      (px h hs) (py h hs) c.U := by
  let := motionKit
  let := bareDepotLaw
  let := PairYears.horizontalLaw
  let := notchLaw
  let := Mountain.harborLaw
  exact pay.bascule_of hp (fun _ => Rush.Film.freights _) ((W.act d hd).grilles hp _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
