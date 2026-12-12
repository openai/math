import OAI.Geometry.Skein.GradedTrace
import OAI.Geometry.Skein.Projection.SeparatedInputs

/-!
The selected word of a generic link is realized on a strip containing its support.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

variable (M : GenericLink)

lemma closedReading(M : GenericLink) : ClosedReading M.curve (closedWord M.curve) := by
  obtain ⟨f, d, h⟩ :=
    exists_localizedPerturbation (ClosedMovieMap.constantMovie M.zeroOffSupport M.regular M.generic
        (a := 0) (b := 1) (by simp))
  have i := h.ends.1
  rw [slice_pullback_eq _ d.smooth (fun v => d.fixedOutside _ _ left_notMem_Ioo
        one_mem_unitSegment), slice_constantMovie] at i
  exact i

end BallEvaluation

end

end OAI.Geometry.Skein.Projection
