module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Picard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.QueryCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.SimultaneousCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LightClosure
import OAI.NumberTheory.Langlands.Digit.PeriodClosure
import OAI.NumberTheory.Langlands.EN.PredictionClosure
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.NarrowProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI.CueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Build
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Fr.API.Full
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldClosure
import OAI.NumberTheory.Langlands.PNT.Picard
import OAI.NumberTheory.Langlands.Fr.Observation.Partial
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open ArithmeticShtukas LatticeModifications

theorem haveQuery : QueryTheorem := by
  have := PNT.idealTheorem
  have := Arith.haveGroupingKit
  have := Compression.lightAPI
  have := Digit.api
  have := Digit.periodAPI
  have := Digit.shellAPI
  have := ShellProof.playedAPI
  have : EchoKit := {
    toObservation := Fr.Observation.of_played
    toAPI := Digit.api
    frame := Fr.API.proved
    fold p := Pulse.foldFull p }
  have := EN.predictionResults
  have := Meters.NarrowProof.bounds
  exact readyQuery fun F => ⟨PNT.IdealTheorem.neBot _, PNT.ideals _, rfl,
    PNT.IdealTheorem.degree_one _⟩

theorem havePicard : Picard := by
  have := PNT.picardNet
  have := SensorSample.haveSensorSamples_of_net
  have := Arith.haveSun
  have := BX.theory
  have := GLift.CueAPI.proved
  have := EN.readingComparisonResults
  have := Base.haveHome
  have := Arith.LimitSpecAPI.proved
  have := Arith.GoodModelAPI.proved
  exact readyPicard haveQuery

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
