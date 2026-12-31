module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

variable [Serre.Available.{0}] [HaveLocale]
open scoped Flume Shuttles
variable [Flume] [Shuttles] [Brew] [Blend] [Reamp.{0}]
variable [∀ R : Wall.Roster, Wall.WTProgram R]

variable {c : Census} {b : Basic F g.n g.b}

def Spiral.estate (W : Hanger g) (e : Spiral g W.P W.T b) (p : Townhall W.toAgora c) :
    Estate W.street where
  galaxy := e.galaxy
  a d hd := p.tariff d hd (b.weight (W.scope d hd))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
