module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

variable [Serre.Available.{0}] [HaveLocale]

open scoped Flume Shuttles
variable [Flume] [Shuttles]

namespace Townhall
variable {W : Agora g} {c : Census} (p : Townhall W c)
variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

variable [Wall.WTProgram ((W.scope d hd).roster Unit)]

def tariff (v : (W.scope d hd).Weight) :
    (W.Q d hd).film.Tariff (bareDepot _ .direct) :=
  (p.sash d hd).honor (g.grant (W.scope d hd) v) .direct (p.slot d hd)

end Townhall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
