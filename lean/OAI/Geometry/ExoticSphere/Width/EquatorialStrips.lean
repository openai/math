import OAI.Geometry.ExoticSphere.TorusCollar.Slices
import OAI.Geometry.ExoticSphere.Width.HandleStrips
import OAI.Geometry.Manifold.Collars.PrismUnions

/-!
Identify the handle strips and their loops in the native angular coordinates of the equatorial
tubes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries
open Sweep Decomposition Skein.EnhancedSewing Skein.SweepTrace Manifold.Gluing Manifold.Cutting
  OAI.Algebra.BigradedComplex
open Skein.TangleCategory AnnularWords Skein.CylinderMovie TorusCollar Manifold.TorusGluing
  Manifold.Surface

def annularChart (l : Loop) : Angles × Band → Bars.handlePage.toCollaredPiece.inside.X :=
  fun p => (p.1.1, (annulus l).f (p.1.2, p.2))

def DisjointPages.tieEmbedding {N : Manifold.Collars.CollaredPiece 2} (O : DisjointPages N)
    (t : BoundaryLoop) : Angles × Band → N.inside.X :=
  (O.embeddings t.1).f ∘ annularChart t.2

namespace StripFamily

variable {s : PhasedSite .lifted} {A : CylinderAlgebra .lifted}
    {P : TangleCategories} {L : PhaseLift P} (D : SweepHypotheses L)
    {M : Models} {r : CylinderOps} {T : SweepSystem L.phased r M}
    (G : StripFamily loopPair s)

def tieEmbedding (t : BoundaryLoop) : Angles × Band → s.piece.inside.X :=
  (G.strip t.1).f ∘ annularChart t.2

/-- Any positive torus window read within one chart computes the τ signal. -/
lemma hit_coeff_eq (H : PhasedComparison L.phased A) (ro : LiftsTorusTrace L D.bareSweep T)
    (re : ReparamInvariant T)
    (t : BoundaryLoop) (y) (h : UnitSlice M r y)
    (w : FactorsThroughProduct h.f (G.tieEmbedding t)) (n) :
    h.mode T n = ((G.signalRow D).data y (tauX t n)).val := by
  rcases t with ⟨i, l⟩
  let j : (torusBand M).X → Circle × annulusModel.X := fun z => (z.1.2, z.1.1, z.2)
  let a := torusEmbedding M (FramedPoints.empty _)
  have reg : (torusBand M).atlas.LocalDiffeo (smoothCircle.prod annulusModel).atlas j :=
    fun _ => SmoothStructure.cancel_left (a.localDiffeo _) a.inj ((torusBand M).atlas.id_local _)
  let d : CircleFamily s.site annulusModel :=
    (G.strip i).pull (annulus l).pos.regular (annulus l).inj
  let c : CollarEmbedding M s :=
    ⟨d.f ∘ j, SmoothStructure.LocalDiffeo.comp reg d.localDiffeo, d.inj.comp
      (Function.LeftInverse.injective (g := a.f) (fun _ => rfl))⟩
  apply L.inj G.vented _ _
  rw [G.tie_loop, forget_mode L D.bareSweep H ro re c h
    (w.trans ⟨Prod.swap, id, rfl⟩)]
  have q := D.bareSweep.restrict c.strip (G.strip i) (annulus l).f (fun _ _ => rfl) y.tangle
    (x := (1, 0))
  have free : FreelyHomotopic (loops l) (generator.map (annulus l).f) := thread_free l 0
  erw [q, q, read_free D.bareSweep _ _ free, read_free D.bareSweep _ _ free.inverse]
  rfl

end StripFamily
end Width.PageSeries

end

end OAI.Geometry.ExoticSphere

/-! ## Bars via equator -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

namespace Width.PageSeries
open Sweep Decomposition Manifold.Gluing Manifold.Cutting _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Manifold.Surface Manifold.TangentOrientation Decomposition.Bars Bars Incidence
open Sum (inl inr)

abbrev splitting :=
  Manifold.Collars.Prism.pageDecomposition decomposition.bars decomposition.prisms .basic

abbrev coordinate := Manifold.Collars.Prism.Width.basic.east

def stripPlacements :
    Manifold.Collars.CollaredDecomposition pageInterior splitting.page.toCollaredPiece :=
  reindex_G barIndex (Manifold.Collars.Prism.pageCollaredDecomposition decomposition.bars
      decomposition.prisms)

def cutMap :
    Manifold.Collars.Prism.End → splitting.page.toCollaredPiece.inside.X →
      heightSplitting.barPiece.bd.X
  | .top => splitting.cut.right.f
  | .bottom => splitting.cut.left.f

lemma locate_top (j : BarIndex) (z : (pageInterior j).inside.X) :
    splitting.cut.right.f (stripPlacements.componentInteriorMap j z) =
      (split.incl j).edge ((prisms j).extendedFace coordinate .top
          ((pageInterior j).interiorInclusion z)) := by
  erw [splitting.cut.viaRight, Function.comp_apply]
  refine (congrArg splitting.cut.j (stripPlacements.interior_eq j z).symm).trans ?_
  obtain ⟨i, rfl⟩ := barIndex.surjective j
  change splitting.cut.j (stripPlacements.point _ _) = _
  unfold stripPlacements
  rw [reindex_point]
  exact Manifold.Collars.Prism.pageDecomposition_right decomposition.bars
    decomposition.prisms .basic i _

lemma locate_bottom (j : BarIndex) (z : (pageInterior j).inside.X) :
    splitting.cut.left.f (stripPlacements.componentInteriorMap j z) =
      (split.incl j).edge ((prisms j).extendedFace coordinate .bottom
          ((pageInterior j).interiorInclusion z)) := by
  erw [splitting.cut.viaLeft, Function.comp_apply]
  refine (congrArg splitting.cut.i (stripPlacements.interior_eq j z).symm).trans ?_
  obtain ⟨i, rfl⟩ := barIndex.surjective j
  change splitting.cut.i (stripPlacements.point _ _) = _
  unfold stripPlacements
  rw [reindex_point]
  exact Manifold.Collars.Prism.pageDecomposition_left decomposition.bars decomposition.prisms .basic
    i _

lemma locate (e) (j : BarIndex) (z : (pageInterior j).inside.X) :
    cutMap e (stripPlacements.componentInteriorMap j z) =
      (split.incl j).edge ((prisms j).extendedFace coordinate e
          ((pageInterior j).interiorInclusion z)) := by
  cases e
  · exact locate_top ..
  · exact locate_bottom ..

abbrev branch := (disjointPageFamily stripPlacements).tieEmbedding

lemma locate_branch (e) (i : Sweep.Handle) (l y w) :
    cutMap e (branch (i, l) (y, w)) =
      (split.incl (inl i)).edge
        ((prisms (inl i)).extendedFace coordinate e (onPage (annulus l) y w)) :=
  locate e (inl i) (annularChart l (y, w))

abbrev generator : Bool → Loop
  | false => .a
  | true => .b

abbrev pageEnd : Bool → Manifold.Collars.Prism.End
  | false => .top
  | true => .bottom

lemma selfMatch_eq (i : Sweep.Handle) (b : Bool) (x) (h : ClosedBand) (w : Band)
    (eq : 2 * w.val = -h.val) :
    matchInBoundary (selfMatch i b) (x, h) =
      cutMap (pageEnd b)
        (branch (i, generator b) ((matchMatrix i (endMatchIndex b)).act x, w)) := by
  rw [endMatch_eq, ontoBand_eq _ _ _ _ eq, locate_branch,
    show annulus (generator b) = generatorAnnulus b from by cases b <;> rfl,
    (prisms (inl i)).extendedFace_off _ _ (generator_outside_collar b _ w)]
  cases b <;> rfl

def ParameterEq (h : ClosedBand) (u : OpenUnit) : Prop := coordinate.profile u.val = -h.val

lemma parameterEq_small (h : ClosedBand) (u : OpenUnit) (r : u.val ≤ 1/64) (g : u.val = -h.val) :
    ParameterEq h u :=
  (Manifold.Collars.Prism.Width.basic.east_near u.val (by
    rw [abs_of_nonneg u.prop.1.le]
    exact r.trans (by norm_num [Manifold.Collars.Prism.Width.basic]))).trans g

lemma parameterEq_depth (h : ClosedBand) (lo : h.val < 0) :
    ∃ u, ParameterEq h u := by
  obtain ⟨w, q⟩ := coordinate.wide.surjective (Manifold.Collars.Prism.center h)
  have eq : coordinate.profile w.val = -h.val := congrArg Subtype.val q
  exact ⟨⟨w.val, coordinate.profile.strict.lt_iff_lt.mp
    (Manifold.Collars.Prism.Width.basic.east_zero.trans_lt ((neg_pos.mpr lo).trans_eq eq.symm)), w.prop.2⟩, eq⟩

lemma pageBoundary_eq (j : BarIndex) (y) (h : ClosedBand) (u : OpenUnit) (c : ParameterEq h u) :
    (prisms j).extendedFace coordinate .top ((prisms j).page.body.collar.map (y, toHalf u)) =
      (prisms j).side (y, h) := by
  rw [(prisms j).extendedFace_arc, ← (prisms j).arc_center]
  exact congrArg _ (Prod.ext rfl (Subtype.ext c))

lemma perimeter_eq (i : Sweep.Handle) (x) (h : ClosedBand) (u : OpenUnit) (c : ParameterEq h u) :
    matchInBoundary (peripheralMatch i) (x, h) =
      cutMap .top (branch (i, .d) ((matchMatrix i 2).act x, slotDepth u)) := by
  erw [peripheralMatch_eq, locate_branch, show annulus .d = peripheralAnnulus from rfl,
    onPage_d, depth_slot, pageBoundary_eq (inl i) _ _ _ c]
  rfl

open Decomposition.Seams

lemma cord_eq (j : Fin 2) (x) (h : ClosedBand) (u : OpenUnit) (c : ParameterEq h u) :
    matchInBoundary (cableMatch j) (x, h) =
      cutMap .top (stripPlacements.componentInteriorMap (inr ())
        ((vertex 6).body.innerCollar ((boundaryCharts 6).chart (leftCableLeg j) x,u))) := by
  rw [cable_matchInBoundary, locate]
  change _ = (split.incl (inr ())).edge
    ((prisms (inr ())).extendedFace coordinate .top ((vertex 6).body.inner.f _))
  erw [(vertex 6).body.map_innerCollar, pageBoundary_eq (inr ()) _ _ _ c]
  rfl

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere
