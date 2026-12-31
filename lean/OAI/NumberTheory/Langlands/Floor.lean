module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! # Horizontal stage calculation kit (without Division) -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

/-- The kit. -/
structure DanceFloor (m : PrimeMotion P G) : Prop where
  ambient : Arith.Ambient R
  optimizer : m.sample.OptimizerLaws
  regular : m.D.sub.Regular
  horiz (c) : (m.horiz c).Good c
  compatible (c) : (m.horiz c).R.Compatible
  translate (c) : m.D.TranslateLaw c

class DanceFloorAPI : Prop where
  floor
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.NeutralTensor]
      {l : t.Label G} {m : PrimeMotion P G}
      (h : l.RunSetup m) : DanceFloor m

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup

open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G}

theorem floor [DanceFloorAPI] (h : l.RunSetup m) : DanceFloor m := DanceFloorAPI.floor h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup
