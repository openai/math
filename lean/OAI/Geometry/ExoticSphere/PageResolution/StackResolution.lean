import OAI.Geometry.ExoticSphere.PageResolution.PageEvaluations
import OAI.Geometry.ExoticSphere.Pages.StackResolution

/-!
The resolution of a page stack is expressed in the chosen generators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageResolution

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve Annulus.MixedDiagrams
  Pages.StackResolution

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {n : ℕ} {b : CylinderOps}
    {F : Skein.TangleOperad.PerfectAction H R} {g : MixedEvaluation F.action}

lemma PageSummands.evaluateDiagram_generator (L : PageSummands H R n) (i : MulticurveLabel n) :
    (pageCategory H R n).GeneratedInDegrees L.top (fun j d => j.Below i ∧ d = 0)
      (generator H R i) := by
  obtain ⟨k, j, r, ⟨p⟩⟩ := L.split i
  exact .biproduct (pageHull H R n).perfect p (fun t => .self (j t) ⟨r t, rfl⟩)

def PageEvaluations.resolveStack (T : PageEvaluations F g n b) (L : PageSummands H R n) :
    ResolutionData n L.page b MulticurveLabel.multiplicities where
  gradedObjects := evaluateDiagram F g n
  crossing := evaluateDiagram_cut F g
  isotopy_invariance := evaluateDiagram_flux F g
  stack := T.evaluation_stack
  layer := T.evaluation_pageSummands
  builds_generator i := (L.evaluateDiagram_generator i).monotone fun _ _ h => ⟨h.1.le, h.2⟩

theorem PageEvaluations.builds (T : PageEvaluations F g n b) (L : PageSummands H R n)
    (mono : ∀ i j k : MulticurveLabel n, j.multiplicities ≤ k.multiplicities → crossings i j ≤
        crossings i k)
    (i j : MulticurveLabel n) (melt : HasReducingResolution n i.multiplicities j.multiplicities) :
    (pageCategory H R n).GeneratedInDegrees L.top
      (fun k d => totalDegree d = 0 ∨ crossings i k < crossings i j)
      (stack H R b i j) :=
  (T.resolveStack L).builds_stack (i := i) (j := j) (fun _ _ => rfl) mono melt

end PageResolution

end

end OAI.Geometry.ExoticSphere
