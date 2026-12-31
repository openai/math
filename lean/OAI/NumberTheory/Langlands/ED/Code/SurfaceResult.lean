module

public import OAI.NumberTheory.Langlands.ED.Code.Count
import OAI.NumberTheory.Langlands.ED.Code.Corridor.Crossbridge

/-!
# Proof of surface theta code laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

variable [Phases] [Division] [TorsionData] [PhaseLaws] [TorsionLaws]
variable [UnaryLaws] [InfiniteLaws]

theorem surfaceLaws : SurfaceLaws := by
  constructor
  · exact fun hs hd _ hp u => multi_positive hs hd hp u
  · exact fun hs hd u _ _ h _ _ hk => Corridor.bridge hs hd u h hk

end OAI.NumberTheory.Langlands.ED.Code
