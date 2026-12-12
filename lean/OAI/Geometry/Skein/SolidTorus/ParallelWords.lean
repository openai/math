import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.Skein.SolidTorus.OrientedCores

/-!
Ordered rows of points realize signed words. Rows of weight zero lift to the phased category.
-/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein ExoticSphere.Holonomy
  ExoticSphere.Pages.PlanarCurves TangleCategory ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases

private local instance : T2Space annulusInterior.X := annulusInterior.hausdorff

lemma rows_exist (g : FramedDiagrams) {h} (x : Word h) (s : Fin x.n → Band)
    (hs : StrictMono s) :
    ∃ y : EnhancedSewing.PhasedTangle (nil h annulusSlab),
      ParallelCircles x.toSigns s y.tangle.w := by
  have l : (site (nil h annulusSlab)).RealizedClosedWeight (cohomologyClass _ (wordFrame x s)) := by
    cases h with
    | bare => exact g.live_bare (i := site (nil .bare annulusSlab)) rfl _
    | lifted =>
      have k := chargeIso.injective ((wordFrame_charge x hs).trans
        ((x.balanced rfl).trans (map_zero chargeIso).symm))
      rw [k]
      exact nil_realizedClosedWeight ..
  obtain ⟨t, e⟩ := g.exists_tangle_with_framing (wordFrame_regular x s) l
  exact ⟨basedTangle _ t, e.symm ▸ wordFrame_rows x hs⟩

lemma exists_lift_of_parallelCircles (g : FramedDiagrams) {x : Signs} {s} (y : EnhancedSewing.PhasedTangle
      (nil .bare annulusSlab))
    (a : ParallelCircles x s y.tangle.w) (e : x.weight = 0) :
    ∃ z : EnhancedSewing.PhasedTangle (nil .lifted annulusSlab), z.forget = y := by
  obtain ⟨z, k⟩ := rows_exist g (h := .lifted) ⟨x, fun _ => e⟩ s a.mono
  exact ⟨z, PhasedTangle.ext (rows_unique k a) (y.compatiblePhase.bare_eq_one rfl).symm⟩

end

end OAI.Geometry.Skein.SolidTorus
