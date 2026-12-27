module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Relay

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp
open Canvas Rect

theorem external {B : Basin} {A : B.toContext.AxisRegion} {I : Type} [Fintype I] [LinearOrder I]
    {p : Site} {M : Type} (x : Warp B A I) (w : Swatch p M) (h : A.Separate) :
    Nonempty (x.External w) := by
  exact x.outer w h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp
