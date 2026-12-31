module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Generous
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Flexible.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# Detour: Duty to Park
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

theorem ShiftPay.bascule_of [BareLaw] [Lab.BookLaw] [Price.InitialAPI]
    [PairYears.HorizontalLaw]
    (pay : c.ShiftPay x d hd ha) (hp : (W.act d hd).Polished)
    (goods : ∀ a, (((W.act d hd).plate hp W.shop (W.scope d hd)).dressed a).film.Freights)
    (gates : ((W.act d hd).plate hp W.shop (W.scope d hd)).Grilles) :
    Service.Reader.Bascule (G := W.G S (h.next hs))
      ((W.act d hd).plate hp W.shop (W.scope d hd)) c.drawer (c.reader d hd ha)
      (px h hs) (py h hs) c.U :=
  Service.Reader.Flexible.bascule pay.flex (bareLaw _ _) pay.toOpen goods gates

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
