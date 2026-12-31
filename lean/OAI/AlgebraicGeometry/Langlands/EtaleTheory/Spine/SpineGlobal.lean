module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.UpperWeights.UpperStatement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.EtaleAPI
public import OAI.NumberTheory.Langlands.BdRPlus.Ainf
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Frobenius
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Clock
import OAI.AlgebraicGeometry.Langlands.TrCurve.EtaleClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.UpperTheorem
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.EtaleClosure

/-! # Upper weights and period comparison

Continues Spine: inputs to Global closure. -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine

open NumberTheory.Langlands

set_option autoImplicit false

attribute [local instance]
  concrete Spine.chowLemma concert Spine.properBC Spine.properAdic Spine.wheelLaws

section

attribute [local instance]
  Spine.affineSpreadLaw Spine.lefschetzAPI RAdic.existsLaws etaleCohomology
  Spine.lynBeam Spine.lynFacts Spine.coverCompactAPI
  Spine.carouselTheory Spine.ribbonTheorem Spine.universalCycle
  Var.semilinearLefschetz Var.clockLefschetz TrCurve.lynFormula

theorem upperWeights : @UpperWeights etaleCohomology := by
  have : Upper.Inputs := by constructor
  exact EtaleTheory.upperWeights

end

open ArithmeticGeometry.Langlands.FF

attribute [local instance] Spine.comparisonAPI

theorem cmpAPI [PeriodRings] [PeriodRingModel] [Theory] [Theta]
    [PeriodRealization] [WittData] [Divisors] : Period.CmpAPI := by
  exact Period.cmpAPI Inf.rzAPI Inf.affineAPI Inf.crystalLocal Inf.genericIso Inf.comparison

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
