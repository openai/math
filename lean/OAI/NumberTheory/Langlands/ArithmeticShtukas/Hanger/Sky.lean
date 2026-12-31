module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe

/-!
# Regular starlight of a hanger

`W.regSky.y` is `W.Rgov.year` by definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
  {g : Config F}

abbrev Hanger.regSky (W : Hanger g) := W.hall.globe W.rdress

end OAI.NumberTheory.Langlands.ArithmeticShtukas
