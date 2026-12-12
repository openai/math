import OAI.CategoryTheory.BigradedDG.LayerDetection
import OAI.Geometry.ExoticSphere.Decomposition.WesternSplitting
import OAI.Geometry.ExoticSphere.Pages.Checkerboard
import OAI.Geometry.ExoticSphere.Western.OrbitCharts
import OAI.Geometry.ExoticSphere.Western.PageWrithe
import OAI.Geometry.ExoticSphere.Western.SplitLinks

/-!
Applying the page functor to a checkerboard triangle bounds the shifts needed for generators of
smaller intersection number.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open Set Function Filter _root_.Topology OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
  Decomposition Skein.FramedCurve
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Manifold.TorusGluing
open Incidence Decomposition.Western Decomposition.Seams
open scoped VertexCharge.CohomologyCharts

variable (c : Bool)

open Skein.EnhancedSewing AnnularWords Annulus.MixedDiagrams
open Skein.PhasedTangle hiding Fiber LocalPhases

theorem hasPhaseLift_of_noTwoTorsion (g : FramedDiagrams) (M : Manifold.Collars.CollaredPiece 2)
    (tf : NoTwoTorsion M.inside.X) :
    WritheCorrection.HasPhaseLift M := by
  intro a u hu off onS
  have tw := g.regular_pic a
  have free : cohomologyClass (Inner M) a.w = 0 := by
    apply tf
    refine (tw.pic.mul tw.pic).eq_zero.mpr ⟨u, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ Skein.TangleCategory.support a.w
      · obtain ⟨f, hf⟩ := (tw.frameRegularity x).normal hx
        have sec := (tw.frameRegularity x).phase hx hf
        exact (sec.mul sec).sectionWithinAt_iff_ratio.mpr (by
          rw [continuousWithinAt_univ, ← sq]
          exact onS x hx f hf)
      · have sec := Skein.FramedFamily.phaseLine_off hx
        exact (sec.mul sec).sectionWithinAt_iff_ratio.mpr (by
          rw [continuousWithinAt_univ, mul_one, div_one]
          exact off x hx)
    · exact mem_cocompact.mpr ⟨_, hu, fun x hx =>
        of_not_not (fun h => hx (subset_closure (show x ∈ mulSupport u from h)))⟩
  obtain ⟨w, e⟩ :=
    g.exists_tangle_with_framing (i := (Skein.TangleOperad.Color.empty .lifted M).background) tw
      (free ▸ nil_realizedClosedWeight ..)
  exact ⟨basedTangle _ w, Skein.FramedFamily.tangle_ext e⟩

theorem hasPhaseLift (g : FramedDiagrams) (T : VertexModels) :
    WritheCorrection.HasPhaseLift (filledPage c).toCollaredPiece :=
  hasPhaseLift_of_noTwoTorsion g _ (noTwoTorsion c T)

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts

open Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap PageResolution
open Decomposition.Western Annulus.MixedDiagrams Coordinates

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}

def ofPresentation (a : PagePresentation) (top : MulticurveLabel 3 → pageCategory H R 3)
    (g : FramedDiagrams) (c : Bool) :
    PageBounds (filledPage c).toCollaredPiece (sheet top) :=
  ofEmbedding Decomposition.Seams.vertexModel c
    (thickening a.orientedTransport c)
    (fun i : MulticurveLabel 3 => nodeCrossingPairs a.orientedTransport c i.multiplicities)
    (hasPhaseLift c g Decomposition.Seams.vertexModel)

def chartsOfPresentation (a : PagePresentation) (top : MulticurveLabel 3 → pageCategory H R 3)
    (g : FramedDiagrams) :
    (k : Side) → PageBounds (orientedPagePiece a.toWestPages k) (sheet top)
  | .B => ofPresentation a top g false
  | .C => ofPresentation a top g true

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

open _root_.OAI.Geometry.ExoticSphere.Western.Cap
open PageCharts Decomposition.Western

abbrev PageCharts.chartOnSide :=
  ofPresentation presentation Pages.Checkerboard.fourCuffPage.top
    Annulus.MixedDiagrams.mixedEvaluation.toFramedDiagrams

def pageCharts :
    (k : Side) → PageBounds (orientedPagePiece Decomposition.westPages k)
      (Pages.checkerboardPages .four).val :=
  chartsOfPresentation presentation Pages.Checkerboard.fourCuffPage.top
    Annulus.MixedDiagrams.mixedEvaluation.toFramedDiagrams

end Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.IntersectionBound
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Pages _root_.OAI.Geometry.ExoticSphere.Western.Cap

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2} (C : PageBounds W s) {b : CylinderOps}

def pageFunctor : s.category ⥤ₕ perfectCategory h R W :=
  (h.extendMap (R.unaryPlacementAction .lifted _ _ C.emb)).lift

lemma pageFunctor_include (z) :
    (perfectCategory h R W).Isomorphic ((pageFunctor C).obj (s.hull.includeObj z))
      (obj h R ((R.emptyBoundaryOps.one .lifted _ _ C.emb).obj z)) :=
  (Morita.BundledCategory.CohomologyNatIso.ofDerivedIso
      ((pageFunctor C).after s.hull.inclusionFunctor)
    ⟨_, (R.unaryPlacementAction .lifted _ _ C.emb).compose (WritheCorrection.perfectHull h R W).inclusion⟩
    (h.extendMap (R.unaryPlacementAction .lifted _ _ C.emb)).comparison.symm).isomorphic z

lemma pageFunctor_shift (x : s.category) (d : ℤ) :
    (perfectCategory h R W).Isomorphic ((pageFunctor C).obj (s.hull.shift (writheShift d) x))
      (center d ((pageFunctor C).obj x)) :=
  ⟨((s.hull.perfect.shift.some.iso _ _).map (pageFunctor C)).compare
    ((WritheCorrection.perfectHull h R W).perfect.shift.some.iso _ _)⟩

lemma pageFunctor_generator (i : s.Label) :
    (perfectCategory h R W).Isomorphic ((pageFunctor C).obj (s.generator i)) (C.page i) :=
  pageFunctor_include C _

lemma pageFunctor_stack (u v : s.Label) :
    (perfectCategory h R W).Isomorphic ((pageFunctor C).obj (s.stack b u v))
      (C.stackedPage b u v) :=
  pageFunctor_include C _

abbrev ShiftBound (x : s.category) (n : ℤ) :=
  s.category.GeneratedInDegrees s.simple (fun _ d => n ≤ totalDegree d) x

lemma lowerBound_of_fewerIntersections (p : s.category.ShiftSupport s.simple)
    (base : s.GeneratorLaws)
    {i x n} (small : C.GeneratedBelow i x) (floor : ShiftBound x n) :
    C.LowerComplexity i n ((pageFunctor C).obj x) := by
  let cuts := fun j d => C.num j < C.num i ∧ n ≤ totalDegree d
  have inPage : s.category.GeneratedInDegrees s.simple cuts x :=
    (p.builds ..).mpr (fun _ _ peak =>
      ⟨(p.builds ..).mp small _ _ peak, (p.builds ..).mp floor _ _ peak⟩)
  apply (inPage.push (pageFunctor C)).of_generators (WritheCorrection.perfectHull h R
      W).perfect.shift.some
  intro j d a
  apply Morita.BundledCategory.GeneratedInDegrees.retract ((base.simple_retract j).some.map
      (pageFunctor C))
  exact (Morita.BundledCategory.GeneratedInDegrees.self j (by rw [add_zero]; exact a)).isomorphic (pageFunctor_generator C j).symm

lemma flat_shift (base : s.GeneratorLaws) (d : ℤ) (i) :
    s.category.GeneratedOnDiagonal s.simple (s.hull.shift (writheShift d) (s.generator i)) := by
  unfold Morita.BundledCategory.GeneratedOnDiagonal
  apply Morita.BundledCategory.GeneratedInDegrees.shift s.hull.perfect.shift.some
    (base.diagonalZero_generator i) _
    (s.hull.perfect.shift.some.iso _ _)
  intro j e cost
  rw [add_comm, PageBounds.periodic]
  exact cost

lemma bound_cone {x y z} (t : s.category.FormsTriangle x y z)
    (l : s.category.GeneratedOnDiagonal s.simple x) (m : s.category.GeneratedOnDiagonal s.simple
        y) :
    ShiftBound z (-1) := by
  let a := s.hull.perfect.shift.some
  apply Morita.BundledCategory.GeneratedInDegrees.ext (t.rotate (a.up x))
  · exact Morita.BundledCategory.GeneratedInDegrees.monotone m (fun _ _ e => ge_trans
        (le_of_eq e.symm) (by decide))
  apply Morita.BundledCategory.GeneratedInDegrees.shift a l _ (a.up x)
  intro i d cost
  rw [add_comm, ← sub_eq_add_neg, Morita.delta_sub, cost]
  exact le_rfl

lemma bound_fiber {x y z} (t : s.category.FormsTriangle x y z)
    (m : s.category.GeneratedOnDiagonal s.simple y) (r : s.category.GeneratedOnDiagonal s.simple
        z) :
    ShiftBound x 0 := by
  let a := s.hull.perfect.shift.some
  refine Morita.BundledCategory.GeneratedInDegrees.ext (t.unrotate (a.down z)) ?_
    (Morita.BundledCategory.GeneratedInDegrees.monotone m (fun _ _ e => le_of_eq e.symm))
  apply Morita.BundledCategory.GeneratedInDegrees.shift a r _ (a.iso _ z)
  intro i d cost
  change 0 ≤ 1 + d.1 + (0 + d.2)
  change d.1 + d.2 = 0 at cost
  omega

theorem bound_of_checkerboard (ridge : Morita.BundledCategory.HasShiftSupport) :
    C.BoundsOfChecker b := by
  intro base lines hoop comb i large
  obtain ⟨j, rise⟩ := comb i large
  refine ⟨j, fun k => ?_⟩
  obtain ⟨d, e, i', u, v, u', v', x, x', high, t, t', ret, rider, short, short'⟩ := rise k
  have stack := s.diagonalZero_stack b ridge base lines hoop
  refine ⟨d, e, high,
    (pageFunctor C).obj (s.generator i'), C.stackedPage b u v, (pageFunctor C).obj x,
    (pageFunctor C).obj (s.generator j), C.stackedPage b u' v', (pageFunctor C).obj x',
    (t.map (pageFunctor C)).isomorphic (pageFunctor_shift ..) (pageFunctor_stack ..) (.refl ..),
    (t'.map (pageFunctor C)).isomorphic (.refl ..) (pageFunctor_stack ..) (pageFunctor_shift ..),
    ?_, rider,
    fun _ w => (w.isomorphic (pageFunctor_generator ..)).subset,
    lowerBound_of_fewerIntersections C (ridge.shiftSupport _ lines) base short
      (bound_cone t (flat_shift base ..) (stack ..)),
    lowerBound_of_fewerIntersections C (ridge.shiftSupport _ lines) base short'
      (bound_fiber t' (stack ..) (flat_shift base ..))⟩
  intro p w
  rw [← w.isomorphic (pageFunctor_generator C i)]
  exact w.retract (ret.some.map (pageFunctor C))

end Western.IntersectionBound

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.Western

theorem checkerboard_degree_bound :
    ∀ k, (pageCharts k).BoundsOfChecker Excision.bandAdjunctions.cylinderOps :=
  fun k => IntersectionBound.bound_of_checkerboard (pageCharts k)
    CategoryTheory.BigradedDG.layerDetectors

end OAI.Geometry.ExoticSphere.Western
