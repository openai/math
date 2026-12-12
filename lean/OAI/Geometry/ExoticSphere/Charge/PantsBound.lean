import OAI.Geometry.ExoticSphere.Charge.VertexReflection
import OAI.Geometry.ExoticSphere.PageResolution.PantsGenerators
import OAI.Geometry.ExoticSphere.VertexCharge.RibbonIsotopy
import OAI.Geometry.Manifold.Collars.PageSuspension

/-!
The pair of pants supplies a finite upper bound in homological degree for the vertex action.
-/

/-! ## Pants finite bound -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Offset.VertexAction

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
  Skein.TorusSlopes
open Skein.PhasedTangle hiding Fiber LocalPhases
open Manifold.Gluing
open OAI.Algebra.BigradedComplex Incidence
open Collar SlotActions Annulus.MixedDiagrams
open scoped VertexCharge.CohomologyCharts

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}

open Manifold.Collars.InteriorCuts PageResolution
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
variable {b : CylinderOps}

/-- Mapping torus low bound on opposite layers of generators. -/
def PantsNonpositive (e : GeneratingFamily R b) : Prop :=
  ∀ (Y : Manifold.Collars.CollaredPiece 2) (l : CylinderCover (Pages.PlanarCurves.page 2) Y.inside)
  (x z : pantsWire), e.member x → e.member z →
    Nonpositive (R.emptyBoundaryCategory .bare Y).bundled
      ((R.emptyBoundaryOps.one .bare (Pages.PlanarCurves.slab 2) Y l.um).obj x)
      ((R.emptyBoundaryOps.one .bare (Pages.PlanarCurves.slab 2) Y l.zm).obj z)

abbrev Page := Pages.PlanarCurves.page 2

abbrev pantsSlab := Pages.PlanarCurves.slab 2

namespace PantsNonpositive
variable {e : GeneratingFamily R b} (k : PantsNonpositive e)
variable {Y : Manifold.Collars.CollaredPiece 2}

include k in
lemma vac (l : CylinderCover Page Y.inside) :
    Nonpositive (R.emptyBoundaryCategory .bare Y).bundled emptyTangle emptyTangle := by
  have h := k Y l _ _ e.vac e.vac
  rwa [R.emptyBoundaryOps.unary_empty, R.emptyBoundaryOps.unary_empty] at h

variable (K : F.action.OperadLaws)

private lemma builds (e : GeneratingFamily R b)
    (p : Manifold.Collars.OrientedEmbedding pantsSlab.inside Y.inside)
    (x : TranslationClasses.Site H R pantsSlab) :
    (TranslationClasses.Site H R Y).Thick
      (fun z => ∃ i, e.member i ∧ z = F.action.objectOfBasedTangle
          ((R.emptyBoundaryOps.one .bare pantsSlab Y p).obj i))
      ((translationClassesOp K p).obj x) := by
  let s := H.hull (R.emptyBoundaryCategory .bare pantsSlab)
  have gen := (e.generates.transOp s.inclusionFunctor s.generates).builtFrom x
  apply BuiltFrom.thick _ (H.hull _).perfect
  refine gen.map (translationClassesOp K p) ?_
  rintro _ ⟨⟨i, h⟩, rfl⟩
  refine BuiltFrom.isomorphic ?_ (K.insertOne_objectOfBasedTangle
      (R.emptyBoundaryOps.one .bare pantsSlab Y p) i).symm
  exact .of ⟨_, h, rfl⟩

include k in
lemma pants_hom_bounded (l : CylinderCover Page Y.inside)
    (x y : TranslationClasses.Site H R pantsSlab) :
    BoundedAbove (TranslationClasses.Site H R Y) ((translationClassesOp K l.um).obj x)
      ((translationClassesOp K l.zm).obj y) := by
  refine BoundedAbove.both (builds K e ..) (builds K e ..) ?_
  rintro _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
  exact ((k _ l _ _ hx hy).map (H.hull _).inclusionFunctor (SupportReflection.ff
        (H.hull _).fullyFaithful)).boundedAbove

end PantsNonpositive

def SplitWeight {X Y : Manifold.Collars.OrientedManifold 3}
    (p : Manifold.Collars.OrientedEmbedding X Y) :
    Prop :=
  ∃ j : Skein.FramedCurve.Charge Y →+ Skein.FramedCurve.Charge X, Function.LeftInverse j
    (pushCharge p)

namespace SplitWeight
variable {X Y Z : Manifold.Collars.OrientedManifold 3} {p : Manifold.Collars.OrientedEmbedding X Y}

lemma comp (s : SplitWeight p) {q : Manifold.Collars.OrientedEmbedding Y Z} (t : SplitWeight q) :
    SplitWeight (p.comp q) := by
  obtain ⟨j, h⟩ := s
  obtain ⟨i, k⟩ := t
  refine ⟨j.comp i, fun x => ?_⟩
  have e : pushCharge (p.comp q) x = pushCharge q (pushCharge p x) :=
    Topology.HermitianLine.Hc.push_comp p.embedding q.embedding x
  rw [e, AddMonoidHom.comp_apply, k, h]

variable (g : MixedEvaluation F.action)

include g in
lemma zero (s : SplitWeight p) {a : Ribbon X.toOpenManifold} (ha : (a.place p).AdmitsFraming 0) :
    a.AdmitsFraming 0 := by
  obtain ⟨j, h⟩ := s
  obtain ⟨w, t, f⟩ := g.orient _ a
  have z := f.accept t
  obtain ⟨v, e⟩ := LegInsertions.even_weights g _ _ _ _ ha (z.place p)
  have u := congrArg j e
  erw [map_zero, map_add, map_add, h] at u
  rw [u]
  exact z.even _

lemma exists_pullback (K : F.action.OperadLaws) {M N : Manifold.Collars.CollaredPiece 2}
    {p : Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (s : SplitWeight p) (free : NoTwoTorsion N.inside.X)
    {a y} (h : y ∈ g.val (Skein.TangleOperad.Color.empty .bare N) 0 a)
    (r : a.s ⊆ Set.range p.f) :
    ∃ x d, (TranslationClasses.Site H R N).RetractOfCopies y ((translationClassesOp K p).obj x)
      d := by
  obtain ⟨b, rfl⟩ := a.place_range p r
  obtain ⟨x, hx⟩ : (g.val (Skein.TangleOperad.Color.empty .bare M) 0 b).Nonempty :=
    g.val_ne.mpr ⟨g.live_bare (i := (Skein.TangleOperad.Color.empty .bare M).background) rfl _, s.zero g (g.val_accept h)⟩
  obtain ⟨e, d⟩ := R.emptyBoundaryOps.unary_supported .bare _ _ p
  have t := g.val_uno _ d hx
  rw [e, map_zero] at t
  obtain ⟨_, ⟨j⟩⟩ := g.val_bare free h t
  exact ⟨x, _, j.mutuallyGenerate.1⟩

lemma slot (p : Manifold.Collars.OrientedEmbedding pantsSlab.inside VertexCharge.pantsBundle)
    (f : Band → Circle) (eq : ∀ x h, p.f (x, h) = (f h, x)) : SplitWeight p :=
  VertexCharge.slot_split (Pages.PlanarCurves.cuff none (1, 1/2) : Page.X) p.embedding f eq 2

lemma base {b : Bool} (T : VertexCharge.VertexModel Y b) (h : b = false) : SplitWeight T.base := by
  refine ⟨((T.prodChargeClass h).trans (VertexCharge.pageBundleChargeClass 2).symm).toAddMonoidHom,
      fun x => ?_⟩
  exact (VertexCharge.pageBundleChargeClass 2).symm_apply_eq.mpr (T.prodChargeClass_base h x)

end SplitWeight

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam} (T : VertexCharge.SeamModel P i)

def pantsPlacement (h : VertexCharge.cable i = false) :
    CylinderCover Page (VertexCharge.piece P i).inside :=
  ((Suspension.circle Page).post T.base (by
    intro y
    rcases T.cover y with e|⟨e,_⟩
    · exact e
    simp [h] at e)).cylinderCover

variable (g : MixedEvaluation F.action)

private lemma pull (K : F.action.OperadLaws) (h : VertexCharge.cable i = false)
    (p : Manifold.Collars.OrientedEmbedding pantsSlab.inside VertexCharge.pantsBundle)
      (f : Band → Circle)
    (eq : ∀ x d, p.f (x, d) = (f d, x))
    {x} (hx : ActionComparison.TransverseStack T g x) :
    ∃ y d, (F.action.category (vertexSite P i)).RetractOfCopies x
      ((translationClassesOp K (p.comp T.base)).obj y) d := by
  obtain ⟨s, u, v⟩ := hx
  obtain ⟨z, m, r⟩ := T.assembledRibbons_transverseSlope (no := LegInsertions.no) (f 0) u
  rw [g.val_move _ _ m] at v
  refine ((SplitWeight.slot p f eq).comp (.base T.toVertexModel h)).exists_pullback g K
    T.toVertexModel.twiceFree v ?_
  intro x a
  obtain ⟨y, rfl⟩ := r a
  exact ⟨(y, 0), congrArg T.base.f (eq ..)⟩

variable {e : GeneratingFamily R b} {K : F.action.OperadLaws}

lemma raw_boundedAbove (K : F.action.OperadLaws) (h : VertexCharge.cable i = false)
    (k : PantsNonpositive e)
    {x y} (hx : ActionComparison.TransverseStack T g x) (hy : ActionComparison.TransverseStack T g
        y) :
    BoundedAbove (F.action.category (vertexSite P i)) x y := by
  let l := (Suspension.circle Page).cylinderCover
  obtain ⟨a, _, p⟩ :=
    VertexAction.pull T g K h l.um (fun d => spin (3*d.val/8 + 0)) (fun _ _ => rfl) hx
  obtain ⟨b, _, q⟩ :=
    VertexAction.pull T g K h l.zm (fun d => spin (3*d.val/8 + 1/2)) (fun _ _ => rfl) hy
  exact BoundedAbove.of_chain_bound p q (k.pants_hom_bounded K (pantsPlacement T h) a b)

lemma transverseBound {m : PlacementData AnnularWords.models P} {a : GeometricActions H R b m .bare}
    (d : ShortLegs m) (w : a.PerfectComparison K) (k : PantsNonpositive e) :
    (actionComparison d w).TransverseBound T g :=
  fun h _ _ hx hy =>
    (SupportReflection.of_localization (w.localizeHull_vertex i)).boundedAbove
      (raw_boundedAbove T g K h k hx hy)

end Charge.Offset.VertexAction

end

end OAI.Geometry.ExoticSphere
