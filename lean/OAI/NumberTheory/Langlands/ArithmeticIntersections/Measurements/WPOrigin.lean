module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.W.WClosure
import OAI.NumberTheory.Langlands.Bose.NuClosure
import OAI.NumberTheory.Langlands.Bose.ScalarClosure
import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Closure
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.RegisterTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalClosure

/-!
# W and P backbone

Packaging. The interface contains headline results downstream (including
digit cost, sensor comparison); benchmarks in terms of these hypotheses
are in smaller files.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WPOrigin

open WP

theorem assemble [VerticalSystem] [VerticalSystem.Law] [VerticalSystem.TestableAPI]
    (masks : TestAPI → Mask.API) : Results ∧ TestAPI ∧ Mask.API := by
  have := Bose.nuAPI
  have := Bose.scalarAPI
  have := Tensor.sheetAPI
  have := Tensor.Penalty.Amplify.amplifyAPI
  have := OC.pathAPI
  have := OC.wireAPI
  have := Literal.bridgeTheorem
  have := PF.registrar
  have := W.tests
  have := masks W.tests
  refine ⟨?_, W.tests, this⟩
  exact {
    law := inferInstance
    testable := inferInstance
    observe := W.observe
    algebra := digitLaws
    packet := W.packet
    saveRect := W.rectangle
    activation := W.pricing.1
    pricing := W.pricing.2.1
    run := W.pricing.2.2
    station := PF.station
    source := PF.assemble.2.1
    license := PF.assemble.1
    sensor := PF.assemble.2.2
    copying := W.copying
    digitPrice := W.digitPrice
  }

theorem source : ∃ s : VerticalSystem, @Results s ∧ @TestAPI s ∧ @Mask.API s := by
  obtain ⟨s,h,t,M⟩ := exists_verticalSystem
  exact ⟨s,@assemble s h t M⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WPOrigin
