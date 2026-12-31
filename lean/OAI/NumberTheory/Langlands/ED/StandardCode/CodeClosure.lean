module

public import OAI.NumberTheory.Langlands.ED.Code.StarAction
public import OAI.NumberTheory.Langlands.ED.CoreExtension
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Code.InfiniteResult
import OAI.NumberTheory.Langlands.ED.Code.SurfaceResult
import OAI.NumberTheory.Langlands.ED.Code.ConfigResult
import OAI.NumberTheory.Langlands.ED.Code.MatchingResult
import OAI.NumberTheory.Langlands.ED.Code.StarResult

/-!
# Scoped instances for theta-code results

Not depending on the standard model; usable with it. In a final
closure with the ED upstreams, import `OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion` and
`open scoped OAI.NumberTheory.Langlands.ED.Standard OAI.NumberTheory.Langlands.ED.StandardCode`.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.StandardCode

open Code

scoped instance : TorsionCounts := by
  exact torsionCounts

variable [Division] [TorsionData] [Phases] [TorsionLaws] [PhaseLaws] [Compatible]

scoped instance : InfiniteLaws := by
  exact infiniteLaws

scoped instance [UnaryLaws] : SurfaceLaws := by
  exact surfaceLaws

scoped instance [UnaryLaws] : ConfigLaw := by
  exact configLaw

variable [Division.Laws]

scoped instance [CoreAPI.{0}] : RatioLaws := by
  exact ratioLaws

scoped instance [CoreAPI.{0}] [PencilExtension.{0}] : MatchingLaw := by
  exact matchingLaw

scoped instance [UnaryLaws] [PencilExtension.{0}] : StarLaw := by
  exact starLaw

end OAI.NumberTheory.Langlands.ED.StandardCode
