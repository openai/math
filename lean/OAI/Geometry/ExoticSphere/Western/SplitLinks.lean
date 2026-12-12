import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.Western.NodeCohomology

/-!
Admissible page labels are characterized by framed links split between the product side and the
cable side.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open Decomposition Skein.EnhancedSewing AnnularWords Skein.FramedCurve _root_.OAI.Geometry.ExoticSphere.Western.Cap Pages
open Decomposition.Western
open Set Function

open Skein.PhasedTangle hiding Fiber LocalPhases
open Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)
  (shows : ExchangeRealizable)

theorem from_iff {M : Manifold.Collars.CollaredPiece 2} (t : Picture M) (a : Ribbon (Inner M))
    (fits : a.CompatibleFrame t.w) (x : perfectCategory H R M) :
    PageBounds.RepresentedBy (bareTheory F g shows) t x ↔
      x ∈ g.val (Skein.TangleOperad.Color.empty .lifted M) 0 a := by
  constructor
  · rintro ⟨w, b, h, j⟩
    rw [g.val_move _ 0 (fits.isotopic h (g.regular_pic t))]
    exact ⟨_, j⟩
  · rintro ⟨k, j⟩
    exact ⟨-k, a, fits, (neg_neg k).symm ▸ j⟩

include F g in
theorem exists_picture {M : Manifold.Collars.CollaredPiece 2} (a : Ribbon (Inner M)) :
    ∃ t : Picture M, a.CompatibleFrame t.w := by
  obtain ⟨w, tw, ft⟩ := g.orient M.inside a
  obtain ⟨t, rfl⟩ := g.exists_pic tw
  exact ⟨_, ft⟩

variable {s : Page H R} (T : VertexModels) (c : Bool)
    (e : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside
        (filledPage c).toCollaredPiece.inside)
    (n : s.Label → ℕ)
    (nh : WritheCorrection.HasPhaseLift (filledPage c).toCollaredPiece)

theorem admissible_iff_split (x : perfectCategory H R (filledPage c).toCollaredPiece) :
    (ofEmbedding T c e n nh).Elementary (bareTheory F g shows) x ↔
      ∃ f a, IsSplitLink T c f a ∧ x ∈ g.val (Skein.TangleOperad.Color.empty .lifted _) 0 a := by
  constructor
  · rintro ⟨t, ⟨f, a, h, fits⟩, hx⟩
    exact ⟨_, _, h, (from_iff F g shows t a fits x).mp hx⟩
  · rintro ⟨f, a, h, hx⟩
    obtain ⟨t, fits⟩ := exists_picture F g a
    exact ⟨t, ⟨f, a, h, fits⟩, (from_iff F g shows t a fits x).mpr hx⟩

theorem flagged_iff_split (x : perfectCategory H R (filledPage c).toCollaredPiece) :
    (ofEmbedding T c e n nh).Vanishing (bareTheory F g shows) x ↔
      ∃ a, IsSplitLink T c true a ∧ x ∈ g.val (Skein.TangleOperad.Color.empty .lifted _) 0 a := by
  constructor
  · rintro ⟨t, ⟨a, h, fits⟩, hx⟩
    exact ⟨_, h, (from_iff F g shows t a fits x).mp hx⟩
  · rintro ⟨a, h, hx⟩
    obtain ⟨t, fits⟩ := exists_picture F g a
    exact ⟨t, ⟨a, h, fits⟩, (from_iff F g shows t a fits x).mpr hx⟩

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere
