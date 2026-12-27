module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RETBridge

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
open scoped Analytic

/-- Riemann existence, applied to path detection. -/
theorem exists_detector_weak {K : Type} [Field K] [IsAlgClosed K]
    (X : Sch K) [X.IsAffineCurve] (d m : ℕ) [NeZero m]
    (a : X.pts K) (e : K →+* ℂ) :
    ∃ (D : Cover X) (y : D.fiber a),
      ∀ p : SectArc X a a e, D.walk p y = y ↔ img (ZMod m) d p = 1 := by
  exact exists_detector_impl X d m a e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
