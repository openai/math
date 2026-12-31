module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

/-!
# Estate-end donor arrangement
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g}

/-- Chandler at an Estate tariff. -/
abbrev chandler (x : Estate W.street)
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (hp : (W.act d hd).Polished) :
    Ketch.Chandler W where
  d := d
  away := hd
  polished := hp
  fare := x.a d hd

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
