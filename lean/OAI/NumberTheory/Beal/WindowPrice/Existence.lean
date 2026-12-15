module

public import OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
public import OAI.NumberTheory.Beal.WindowProtocol.Main
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith

public theorem from_inputs
    [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    (g : Gauss.Existence) (h : SensorFormula)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (System K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hs⟩ := g (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact exists_system_of_sheet Z v.val (Z.sheet hs h)

end OAI.NumberTheory.Beal.WindowPrice
