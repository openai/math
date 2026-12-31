module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.GlistenClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure

/-! Closure: brightness of a hanger's regular starlight. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
  {g : Config F}

public theorem Hanger.regSky_bright (W : Hanger g) [W.B.Valid] [W.T.Valid] :
    W.regSky.Bright := by
  have := TowerAPI.proved
  have h : W.T.unary.mass = len W.B.R.N :=
    funext fun X =>
      (W.T.D.sub.incl.mass_eq X).trans
        (WireSys.mass_ofCategory _ ((W.B.R.nInclT.seq W.B.R.genT) X))
  exact (Solo.Glistens.proved W.toPalace).bright ⟨_, W.rdress⟩ h W.T.complete.attained

end OAI.NumberTheory.Langlands.ArithmeticShtukas
