module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crossing
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleSplay
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleEcho

/-!
# Crossing realization

* `Shuttle`: descend generic natural transformations on all-width pencils
  once the arrow at width 0 is integral.
* `ShuttleLength`: after passing to the fiber category, a denominator
  invertible at width 0 remains so at all widths.
* `ShuttleAlign`: align two horizontal pencils through beacon signatures in
  the fiber category. Use generic axis reconstruction plus descent.
* `ShuttleSplay`: tensor product signatures align products.
* `ShuttleEcho`: the echo construction is uniform by descent.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Code

theorem echoAPI [Division] [PencilExtension.{0}] : EchoAPI :=
  Shuttle.echoes

theorem crossingAPI [Division] [Division.Laws] [PencilExtension.{0}]
    [TorsionData] [Phases] [TorsionLaws] [InfiniteLaws] [RatioLaws] : CrossingAPI where
  crossings := by
    intro T s hs C _ _ _ g tight
    constructor
    · exact Shuttle.pluck hs tight
    · exact Shuttle.right
    · exact Shuttle.align hs tight
    · exact Shuttle.splay hs tight

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
