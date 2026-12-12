import OAI.Geometry.ExoticSphere.Western.IntersectionBound
import OAI.Geometry.ExoticSphere.Western.ThroughRepresentatives
import OAI.Geometry.Manifold.PlanarMulticurve.ReturnArcs

/-!
The two crossing resolutions give framed through-link diagrams with prescribed intersection counts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Western
namespace ThroughLinks

open Decomposition Skein.EnhancedSewing Annulus.MixedDiagrams

def freight {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
    (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)
    (shows : ExchangeRealizable) (M : Manifold.Collars.CollaredPiece 2) :
    LinkEvaluation M (bareTheory F g shows) where
  evaluate := g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0
  linkRepresentative i := by
    obtain ⟨w, tw, h⟩ := g.orient M.inside i
    obtain ⟨p, rfl⟩ := g.exists_pic (M := M) tw
    exact ⟨p, (bareTheory_normalizedValues F g shows p i h).symm, h⟩
  move h := g.move (Skein.TangleOperad.Color.empty .lifted M) 0 h
  cross t h := g.cross (Skein.TangleOperad.Color.empty .lifted M) 0 (t := t) h

open PageCharts.Coordinates

def returnArcModels (c : Bool) :
    ReturnArc.HasArcModels (W := (Western.filledPage c).toCollaredPiece)
      ((pairedCharts c).sectionCharts (pageChart Western.presentation.orientedTransport c))
      (freight diagramActions mixedEvaluation exchange_realizable
          (Western.filledPage c).toCollaredPiece)
      (PageCharts.chartOnSide c) := by
  refine ReturnArc.exists_arcModels _ ?_ ?_ ?_ ?_
  · exact Manifold.PlanarMulticurve.PageCharts.normalPosition _
  · rfl
  · intro; rfl
  · intro; rfl

def passages (c : Bool) : (PageCharts.chartOnSide c).BaseComparisons Annulus.mixedDiagrams :=
  (returnArcModels c).inputs.twoIntersectionSystems (CrossingChart.switchDiagrams c)

end ThroughLinks

def throughLinkDiagrams : (k : Cap.Side) → (pageCharts k).BaseComparisons Annulus.mixedDiagrams
  | .B => ThroughLinks.passages false
  | .C => ThroughLinks.passages true

end Western

end

end OAI.Geometry.ExoticSphere
