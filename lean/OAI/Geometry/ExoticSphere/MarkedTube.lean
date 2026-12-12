import OAI.Geometry.ExoticSphere.ApertureAlgebra.MarkedSlab
import OAI.Geometry.Skein.FramedTube.ParallelTori

/-!
Concentric rescaling within the band carries the outer marked tube and its framing to the inset
tube.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open Set Function _root_.Manifold Manifold.PartialDiffeomorph
open Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing Manifold.Surface
open CapGluing ExoticSphere Lattice.CollarWidth BoundaryFraming.AlternatingStrips
open Skein.Isotopy CapChart Cap
open WesternCollar Skein.ChartIsotopy
open Skein.FramedTube.ParallelTori
namespace MarkedTube

private abbrev outerTube := WesternCollar.MarkedTube.tube

private abbrev outerDepth := WesternCollar.MarkedTube.outerDepth

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

private abbrev ambient := cut o e

private theorem exists_isotopy_of_nested {X Y : FramedTube (ambient o e).X}
    (b c : OpenUnit) (p : 0 < InsetTube.radialSeparation b) (q : InsetTube.radialSeparation b ≤
        InsetTube.radialSeparation c)
    (fit : ParallelTori.BetweenCuts (S := ambient o e) Y InsetTube.band)
    (anchor : InsetTube.radialMidpoint b + InsetTube.radialSeparation b • InsetTube.spin center =
        InsetTube.radialMidpoint c + InsetTube.radialSeparation c • InsetTube.spin center)
    (hx : ∀ x, X.chart x = chart (InsetTube.rescaleTube b x))
    (hy : ∀ x, Y.chart x = chart (InsetTube.rescaleTube c x)) :
    ∃ m : PositiveDiffeomorph (ambient o e), m.IsotopicIn
      ((ambient o e).gap InsetTube.band.lo InsetTube.band.hi) ∧ TransportsChart X Y m := by
  let u := InsetTube.radialSeparation b / InsetTube.radialSeparation c
  have pc := p.trans_le q
  have pu : 0 < u := div_pos p pc
  apply exists_isotopy_of_compression Y u pu ((div_le_one pc).2 q) fit
  intro x
  rw [hx, hy]
  apply congrArg chart
  refine Prod.ext rfl ?_
  change InsetTube.radialMidpoint b + _ • InsetTube.spin _ = InsetTube.radialMidpoint c +
    _ • InsetTube.spin (contractFiber u x.2)
  rw [contractFiber, map_add, smul_add, ← add_assoc, ← anchor]
  have scale : InsetTube.radialSeparation c * u = InsetTube.radialSeparation b := by dsimp only [u]; field_simp
  rw [map_smul, map_sub, smul_smul, scale, smul_sub]
  abel

theorem exists_isotopy_to_inset : ∃ m : PositiveDiffeomorph (ambient o e),
    m.IsotopicIn ((ambient o e).gap InsetTube.band.lo InsetTube.band.hi) ∧
      TransportsChart outerTube InsetTube.markedTube m := by
  have pos : 0 < InsetTube.radialSeparation outerDepth := WesternCollar.MarkedTube.outer_scale_pos
  have anchored :
      InsetTube.radialMidpoint ExoticSphere.MarkedTube.outerDepth +
        InsetTube.radialSeparation ExoticSphere.MarkedTube.outerDepth • InsetTube.spin center =
      InsetTube.radialMidpoint InsetTube.upperDepth + InsetTube.radialSeparation InsetTube.upperDepth • InsetTube.spin center :=
    (show InsetTube.radialMidpoint ExoticSphere.MarkedTube.outerDepth + InsetTube.radialSeparation ExoticSphere.MarkedTube.outerDepth • InsetTube.spin center = InsetTube.radialPoint InsetTube.referenceDepth from
      WesternCollar.MarkedTube.rescale_markedPoint false).trans (InsetTube.rescaleNormal_mark false).symm
  have outer :
      ∀ x, outerTube.chart x = chart (InsetTube.rescaleTube ExoticSphere.MarkedTube.outerDepth x) :=
        fun _ => rfl
  have inner :
      ∀ x, InsetTube.markedTube.chart x = chart (InsetTube.rescaleTube InsetTube.upperDepth x) :=
        fun _ => rfl
  rcases le_total (InsetTube.radialSeparation ExoticSphere.MarkedTube.outerDepth) (InsetTube.radialSeparation InsetTube.upperDepth) with smaller | larger
  · exact exists_isotopy_of_nested o e _ _ pos smaller (InsetTube.betweenCuts_marked o e) anchored
      outer inner
  obtain ⟨m, hm, ink⟩ := exists_isotopy_of_nested o e _ _ InsetTube.upperDepth_pos larger
    (WesternCollar.MarkedTube.betweenCuts o e) anchored.symm inner outer
  exact ⟨m.symm, hm.symm, ink.symm⟩

end MarkedTube

end

end OAI.Geometry.ExoticSphere
