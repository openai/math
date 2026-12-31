module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Solstice
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.NorthKit.NorthClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BreezeKit.BreezeProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.SouthKit.SouthClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.AtmosphereKit.AtmosphereProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.LeverGate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.PredawnKit.PredawnProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.ScoreBuild
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.SkylineKit.SkylineProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHourKit.BlueHourProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.ArithmeticGeometry.Langlands.BrewProof
import OAI.NumberTheory.Langlands.Wires.ExtensionClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open ArithmeticGeometry.Langlands FundamentalCurve

public theorem API.proved : API := by
  have := LevelSourceAPI.proved
  have := HaveDiagActual.proved
  have := brew_proof
  have := Wires.restrictionKit.{0}
  exact @winter_api Transverse.BaseStrongAPI.proved Transverse.BaseStrongOpAPI.proved
    NorthKit.proved BreezeKit.proved SouthKit.proved AtmosphereKit.proved HandleKit.of
    PredawnKit.of compiler SkylineKit.proved BlueHourKit.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
