import OAI.Geometry.ExoticSphere.AnnularWords.PerfectHull
import OAI.Geometry.ExoticSphere.Charge.PantsBound
import OAI.Geometry.ExoticSphere.SlotActions.StraightGenerators
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring
import OAI.Geometry.Skein.SolidTorus.CableTriangles

/-!
Ribbon normal forms supply generators and block data for the vertex action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.VertexModel
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

variable {Y : Manifold.Collars.OrientedManifold 3} {c : Bool} (T : VertexModel Y c)
variable {P : Ribbon Y.toOpenManifold → Prop}
open Diagram

-- Placing local predicates within `Diagram`.
private def site {X : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding X Y) :
    RegionEmbedding X.orientation univ Y.orientation where
  f := f.f
  positive _ _ := f.preservesOrientation.pointwise _
  inj := f.inj.injOn

lemma reduce_assemble (terms : SkeinInduction Y.orientation univ P) (loom : TorusInduction)
    {x} (e : T.Central x)
    (onto : ∀ s : Free c → OrderedSlopes, P (T.assemble (fun i => (s i).link) x e)) :
    ∀ f, P (T.assemble f x e) := by
  refine reduce_all (fun _ z => ∃ s : OrderedSlopes, z = s.link)
    (fun f => P (T.assemble f x e)) ?_ ?_
  · intro f h
    choose s hs using h
    rw [funext hs]
    exact onto s
  intro f i h
  let p := site (T.collarPlacement i)
  let d : Disjoint p.area (T.assemble (erase f i) x e).s :=
    Disjoint.mono_left (image_subset_range ..) (erase_avoidsCollar f i e).symm
  rw [assemble_split f i e]
  exact loom.toric
    (p.skeinInduction ((terms.sub (subset_univ _)).union' d))
    (fun s _ _ => assemble_update f i e _ ▸ h s.link ⟨_, rfl⟩)
    (f i) (subset_univ _) _

private abbrev flipPantsBundle : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := (Pages.PlanarCurves.page 2).toOpenManifold.prod smoothCircle
  orientation := circleOrientation (Pages.PlanarCurves.page 2).orientation
  hausdorff := inferInstanceAs (T2Space ((Pages.PlanarCurves.page 2).X × Circle))
  secondCountable := inferInstanceAs (SecondCountableTopology ((Pages.PlanarCurves.page 2).X × Circle))

private def flip : Manifold.Collars.OrientedEmbedding flipPantsBundle pantsBundle where
  f := Prod.swap
  inj := Prod.swap_injective
  preservesOrientation := by
    simpa using! Manifold.Orientation.positive_swap (Pages.PlanarCurves.page 2).orientation
      Manifold.Orientation.circleOrientation

def IsotopicIntoCollars :=
  ∀ s, ClosedCurve (Pages.PlanarCurves.page 2).toOpenManifold s →
    ∃ t, Manifold.PlanarIsotopy.IsotopicWithin smoothPlane (Pages.PlanarCurves.puncturedPlane 2)
      (Subtype.val '' s) t ∧
      ∀ x ∈ t, ∃ i, Pages.PlanarCurves.depth (n := 2) i x < 1/4

lemma reduce_low (rules : GenerationRules Y.orientation univ P) (gallery : DiagramInduction)
    (sidle : IsotopicIntoCollars)
    (low : ∀ a, Low a → P (a.place T.base)) :
    ∀ x, P x := by
  have move {x y} (m : Ribbon.Isotopic x y) : P y → P x :=
    rules.motionIn (m.any.mono fun _ _ => subset_univ _)
  intro x
  obtain ⟨a, m⟩ := T.from_pantsBundle x
  obtain ⟨b, rfl⟩ := a.place_range flip fun p _ => ⟨p.swap, rfl⟩
  apply move m
  rw [← Ribbon.place_then]
  let p := site (flip.comp T.base)
  have r := p.generationRules (rules.sub (subset_univ _))
  refine gallery.of_graphs (p := (Pages.PlanarCurves.page 2).orientation) (r.sub (subset_univ _))
    isOpen_univ ?_ b (by rw [univ_prod_univ]; exact subset_univ _) (subset_univ _)
  intro t s hs _ z _ eq _
  obtain ⟨_, d, sh⟩ := sidle s hs
  have proj : ∀ p ∈ (t.place flip).s, p.2.val ∈ Subtype.val '' s := by
    rintro _ ⟨q, hq, rfl⟩
    rw [eq] at hq
    obtain ⟨_, hx, rfl⟩ := hq
    exact ⟨_, hx, rfl⟩
  obtain ⟨b, m, hb⟩ := exists_isotopic_in_collars _ proj d sh
  change P (t.place (flip.comp T.base))
  rw [Ribbon.place_then]
  exact move (m.place T.base) (low _ hb)

lemma refine_to (terms : SkeinInduction Y.orientation univ P)
    (gallery : DiagramInduction) (loom : TorusInduction) (sidle : IsotopicIntoCollars)
    (test : ∀ (x) (h : x ∈ T.CoreRibbons) (s : Free c → OrderedSlopes),
      P (T.assemble (fun i => (s i).link) x (T.coreRibbons_central h))) :
    ∀ x, P x := by
  refine T.reduce_low terms.toGenerationRules gallery sidle ?_
  intro a h
  obtain ⟨_, _, hz, eq⟩ := T.assemble_from_low a h
  rw [eq]
  exact T.reduce_assemble terms loom _ (test _ hz) _

lemma peripheralRibbon_avoids_tube (h : c = true) (f) :
    Disjoint (T.peripheralRibbon f).s (range (T.tube h).f) :=
  disjoint_left.mpr fun _ hp q =>
    let ⟨i, _, _, e⟩ := (T.mem_peripheralRibbon f).mp hp
    disjoint_left.mp (T.collarPlacement_tube i h) ⟨_, e⟩ q

end VertexCharge.VertexModel

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Offset.VertexAction

open Decomposition Skein.EnhancedSewing Skein.FramedCurve Skein.TorusSlopes
open Skein.PhasedTangle hiding Fiber LocalPhases
open Manifold.Gluing
open OAI.Algebra.BigradedComplex Incidence
open Collar SlotActions Annulus.MixedDiagrams
open scoped VertexCharge.CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
section
variable {F : Skein.TangleOperad} (g : MixedEvaluation F) (T : VertexCharge.SeamModel P i)

open Manifold.Surface Manifold.Cutting

lemma can_move_fibers [Manifold.PlanarMulticurve.BoundaryClassification] :
    VertexCharge.VertexModel.IsotopicIntoCollars := by
  intro s hs
  have z : ClosedCurve smoothPlane (Subtype.val '' s) :=
    hs.image (fun _ _ => Skein.FramedFamily.LocalDiffeoAt.immersionAt ((Pages.PlanarCurves.positive_val 2).regular _)) Subtype.val_injective.injOn
  exact Manifold.PlanarMulticurve.Multicurve.realizeTogether_two
    ⟨z.curveSet, z.interiorPoint, by rintro _ ⟨x, _, rfl⟩; exact x.prop⟩ (by norm_num)

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.SolidTorus ActionComparison
  VertexCharge.VertexModel

private lemma generated_by_subset {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {Q : S → Prop} {x} {ok : S → Degree → Prop}
    (h : S.GeneratedInDegrees id ok x) (cell : ∀ y d, ok y d → Q y) : S.BuiltFrom Q x := by
  induction h with
  | cell _ _ u _ c => exact .shift c (.of (cell _ _ u))
  | zero _ z => exact .zero z
  | retract r _ ih => exact .retract r ih
  | ext t _ _ p q =>
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .second t p q

private abbrev GeneratedByDressed (x : F.category (markedSite P i)) : Prop :=
  ∃ flag a, T.NormalForm flag a ∧ x ∈ g.val (markedSite P i) 0 a

private def dressedPlacement (h : VertexCharge.cable i = true)
    (s : VertexCharge.Free (VertexCharge.cable i) → OrderedSlopes) :
    EmbeddedSolidTorus (VertexCharge.piece P i).inside where
  framedLink := T.peripheralRibbon (fun j => (s j).link)
  embedding := T.tube h
  free := peripheralRibbon_avoids_tube T.toVertexModel h _

private lemma dressedPlacement_eq (h : VertexCharge.cable i = true)
    (s : VertexCharge.Free (VertexCharge.cable i) → OrderedSlopes) (a : FramedLink) :
    (dressedPlacement T h s).act a = T.assemble (fun j => (s j).link) (a.place (T.tube h))
      (central_tube _) := Ribbon.union_swap ..

variable [Manifold.PlanarMulticurve.BoundaryClassification]

private lemma dressed_generates (ga : Diagram.DiagramInduction) (lo : Diagram.TorusInduction)
    (bi : ParallelAndCableGeneration g) :
    ∀ a x, x ∈ g.val (markedSite P i) 0 a →
      (F.category (markedSite P i)).BuiltFrom (GeneratedByDressed g T) x := by
  refine T.toVertexModel.refine_to (SlideInvariance.built_terms ..) ga lo can_move_fibers ?_
  rintro z (rfl | ⟨h,a,rfl⟩) s x hx
  · exact .of ⟨_, _, T.centralRibbons_empty.assemble s, hx⟩
  · rw [← dressedPlacement_eq] at hx
    refine generated_by_subset (bi.negativeCabling (dressedPlacement T h s) _
        T.toVertexModel.twiceFree _ hx) ?_
    rintro _ _ ⟨_, ⟨_, ⟨flag, t, rfl, e⟩, rfl⟩, m⟩
    rw [dressedPlacement_eq] at m
    exact ⟨_, _, (T.centralRibbons_wreath (fun _ j => Or.inl (e _ j))).assemble s, m⟩

lemma elementaryGeneration {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R} (g : MixedEvaluation F.action)
    (ga : Diagram.DiagramInduction) (lo : Diagram.TorusInduction)
      (bi : ParallelAndCableGeneration g) :
    ElementaryGeneration T g := by
  intro x
  refine ((H.hull (R.emptyBoundaryCategory .lifted (VertexCharge.piece P i))).generates.builtFrom
      x).bind ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨a, m⟩ := g.draw _ (g.regular (decoratedTangle t) rfl)
  have b := g.val_actual (markedSite P i) (decoratedTangle t) rfl m
  rw [g.unique_live (g.val_live b) (nil_realizedClosedWeight ..)] at b
  exact dressed_generates g T ga lo bi a _ b

end

open Skein.SolidTorus
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} {b : CylinderOps}
variable (g : MixedEvaluation F.action)

lemma axisScalar (k : AnnularWords.AnnularModelAt R b AnnularWords.models .bare) :
    AxisScalar g := by
  let x : AnnularWords.Word .bare := ⟨⟨1, fun _ => true⟩, by simp⟩
  have hx : x.weight = 1 := by simp [x, AnnularWords.Signs.weight,AnnularWords.chargeSign]
  have v := g.normalizedValues_val (coil_eval g k.straight x parallel_axis)
  rw [hx, chargeIso_symm] at v
  let l := k.simpleSystem H
  have z := l.like_small x.weightLabel (by rw [AnnularWords.Word.weightLabel_n])
  exact ⟨_, g.val_like v (z.trans (l.word_eq_power x)).symm, l.scalar _⟩

variable {m : PlacementData AnnularWords.models P} {K : F.action.OperadLaws}
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()} {dust : PhaseErasure R}
variable {s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P dust)}

lemma blockData (T : ∀ i, VertexCharge.SeamModel P i) (w : SlotActions.ActionComparison s K)

    [Manifold.PlanarMulticurve.BoundaryClassification] (ga : Diagram.DiagramInduction) (lo : Diagram.TorusInduction)

    (bi : ParallelAndCableGeneration g) (k : AnnularWords.AnnularModelAt R b AnnularWords.models .bare)
    {e : PageResolution.GeneratingFamily R b} (c : PantsNonpositive e)

    (d : ShortLegs m) (gold : ∀ i, (actionComparison d w.bare).RegularGeneration (T i) g) :
    BlockData g T w where
  shortLegs := d
  axisScalar := axisScalar g k
  regular := gold
  boundedAbove _ := transverseBound _ g d w.bare c
  elementaryGeneration _ := elementaryGeneration _ g ga lo bi

end Charge.Offset.VertexAction

end

end OAI.Geometry.ExoticSphere
