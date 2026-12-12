import OAI.Geometry.ExoticSphere.Charge.FiberPlacements
import OAI.Geometry.ExoticSphere.Charge.FiberRanks
import OAI.Geometry.ExoticSphere.Charge.VerticalCenter
import OAI.Geometry.ExoticSphere.SlotActions.PerfectHullActions
import OAI.Geometry.Skein.LabeledPlacements

/-!
The free boundary actions and scalar action at the filled boundary reduce the vertical fiber
estimate to two initial ranks.
-/

/-! ## Two-rank reduction -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.VerticalFiber
open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open Collar SlotActions
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData AnnularWords.models P}
  {i : Seam}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R}

open Manifold.Gluing

abbrev vertexSite (P : SeamDecomposition r) (h : PhaseMode) (i) :=
  Skein.TangleOperad.Color.empty h (VertexCharge.piece P i)

abbrev slotSite (h : PhaseMode) :=
  Skein.TangleOperad.Color.empty h AnnularWords.models.torus.cylinder

variable (g : MixedEvaluation F.action) (a : GeometricActions H R b m .bare)
variable (T : VertexCharge.SeamModel P i)

abbrev GeneratedByVacuum (i : Seam) (x) (d : Degree) :=
  (a.actionLocalization.localizedHull.vertices i).RetractOfCopies
    ((a.actionLocalization.localizeHull.vertices i).obj x)
    (a.actionLocalization.localizedHull.vertexVacuum i) d

def FiberRepresentative (n : ℕ) (x : (F.action.category (vertexSite P .bare i))) (k : ℤ) : Prop :=
  ∃ l, HasRank T n l ∧ x ∈ g.normalizedValues (vertexSite P .bare i) 0 l k

def RankGenerated (n : ℕ) : Prop :=
  ∃ x k, FiberRepresentative g T n x (2*k) ∧ GeneratedByVacuum a i x (AnnularWords.writheShift k)

structure BaseRanks : Prop where
  pair : RankGenerated g a T 2
  single : VertexCharge.cable i = true → RankGenerated g a T 1

variable {n : ℕ} {K : F.action.OperadLaws}

lemma vacuum_mem_eval (M : Manifold.Collars.CollaredPiece 2) (h : PhaseMode) :
    F.action.objectOfBasedTangle emptyTangle ∈ g.normalizedValues
      (Skein.TangleOperad.Color.empty h M) 0 (Ribbon.empty _) 0 := by
  have p :=
    g.normalizedValues_actual (Skein.TangleOperad.Color.empty h M) (decoratedTangle emptyTangle) rfl
      Ribbon.compatibleFrame_empty
  change F.action.objectOfBasedTangle emptyTangle ∈ g.normalizedValues _
    (cohomologyClass (Inner M) 0) _
    (-g.writhe _ (ColoredLink.empty _)) at p
  rwa [cohomologyClass_zero, g.writhe_empty, neg_zero] at p

lemma vac_fiberRepresentative :
    FiberRepresentative g T 0 (F.action.objectOfBasedTangle emptyTangle) 0 :=
  ⟨_, HasRank.empty, vacuum_mem_eval g ..⟩

variable {a} (w : a.PerfectComparison K)

include w in
lemma zero : RankGenerated g a T 0 :=
  ⟨_, 0, mul_zero (2 : ℤ) ▸ vac_fiberRepresentative g T,
      (w.localizeHullPreservesMark.vacV i).retractOfCopies⟩

variable {g T}

lemma FiberRepresentative.evaluated {x k} (f : FiberRepresentative g T n x k) {l}
    (r : HasRank T n l) :
    x ∈ g.normalizedValues (vertexSite P .bare i) 0 l k := by
  obtain ⟨_, s, p⟩ := f
  rwa [g.move _ _ (r.move s)]

lemma RankGenerated.generated (s : RankGenerated g a T n) {x k}
    (f : FiberRepresentative g T n x k) :
    ∃ d, k = 2*d ∧ GeneratedByVacuum a i x (AnnularWords.writheShift d) := by
  obtain ⟨y, j, ⟨_, r, p⟩, hVacuum⟩ := s
  obtain ⟨d, h, ⟨c⟩⟩ := g.normalizedValues_bare T.toVertexModel.twiceFree (f.evaluated r) p
  refine ⟨-d+j, by specialize h rfl; omega, ?_⟩
  rw [AnnularWords.writheShift_add, AnnularWords.writheShift_neg]
  exact ((c.map (a.actionLocalization.localizeHull.vertices i)).mutuallyGenerate.1).trans hVacuum

def ShortAtDistinguishedBoundary (m : PlacementData AnnularWords.models P)
    (T : VertexCharge.SeamModel P i) :=
  VertexCharge.SeamModel.SupportedInCollar T.distinguishedBoundary
    (m.split T.distinguishedBoundary).l

private lemma FiberRepresentative.enlarge {x k} (f : FiberRepresentative g T n x k)
    (h : ShortAtDistinguishedBoundary m T)
    {z l} {s : Skein.TorusSlopes.OrderedSlopes} (v : VertexCharge.vertical s)
    (p : z ∈ g.normalizedValues (slotSite .bare) 0 s.link l) :
    FiberRepresentative g T (n+s.framedSlopes.length) (F.action.insertTwo
        (m.lay R .bare T.distinguishedBoundary) x z) (k+l) := by
  obtain ⟨_, r, c⟩ := HasRank.exists_disjoint T n
  refine ⟨_, ?_, g.normalizedValues_two _ (m.perfectHull ..) (f.evaluated r) p⟩
  apply HasRank.union
  · rw [m.left, T.fixed _ c _ (show (3 : ℝ)/4 < 1 by norm_num) h]
    exact r
  · rw [m.right]
    exact HasRank.pipe T (HasRank.pipe_leg m _) v

open Skein.TorusSlopes

variable (g) in
private lemma exists_vertical_pair :
    ∃ (s : OrderedSlopes), VertexCharge.vertical s ∧ s.framedSlopes.length = 2 ∧
      ∃ l, (g.normalizedValues (slotSite .bare) 0 s.link l).Nonempty := by
  obtain ⟨_, hw⟩ := heights 2
  refine ⟨_, fiberStack_vert hw, fiberStack_len hw, ?_⟩
  have p : (fiberStack hw).link.AdmitsFraming 0 := by
    have h := (fiberStack hw).accept.even (-VertexCharge.torusBandChargeClass.symm firstSlope)
    rwa [fiberStack_sum, two_smul, map_add, ← neg_add, add_neg_cancel] at h
  obtain ⟨x, k, h⟩ := (g.val_ne (i := slotSite .bare)).mpr ⟨nil_realizedClosedWeight .., p⟩
  exact ⟨_, _, h⟩

include w in
lemma RankGenerated.two_more (s : RankGenerated g a T n) (h : ShortAtDistinguishedBoundary m T)
    (p : RankGenerated g a T 2) : RankGenerated g a T (n+2) := by
  obtain ⟨t, v, e, l, z, q⟩ := exists_vertical_pair g
  have c := (vac_fiberRepresentative g T).enlarge h v q
  rw [e, zero_add, zero_add] at c
  obtain ⟨k, rfl, hVacuum⟩ := p.generated c
  obtain ⟨x, j, f, hxVacuum⟩ := s
  rw [← e]
  refine ⟨F.action.insertTwo (m.lay R .bare T.distinguishedBoundary) x z, j+k,
      mul_add (2 : ℤ) j k ▸ f.enlarge h v q, ?_⟩
  have u := hxVacuum.transR (w.localizeHullPreservesMark.vacV i).symm.retractOfCopies
  have r :=
    u.map ((a.actionLocalization.localizedHull.leg T.distinguishedBoundary).left
        (a.actionLocalization.localizeHull.slots.obj z))
  have y := w.localizeHullPreservesMark.leg T.distinguishedBoundary
  rw [AnnularWords.writheShift_add]
  exact (((y.isomorphic (x, z)).retractOfCopies.transL r).transR
    (y.isomorphic (_, z)).symm.retractOfCopies).trans hVacuum

include w

lemma BaseRanks.rankGenerated (r : BaseRanks g a T) (h : ShortAtDistinguishedBoundary m T)
    (n : ℕ) (u : Even n ∨ VertexCharge.cable i = true) : RankGenerated g a T n := by
  induction n using Nat.twoStepInduction with
  | zero => exact zero g T w
  | one => exact r.single (u.resolve_left (by decide))
  | more n ih _ =>
    exact RankGenerated.two_more w (ih (u.imp_left (by simp only [Nat.even_iff]; omega))) h r.pair

lemma BaseRanks.generated (r : BaseRanks g a T) (h : ShortAtDistinguishedBoundary m T)
    {l} (v : HasRank T n l) {x k} (p : x ∈ g.normalizedValues (vertexSite P .bare i) 0 l k) :
    ∃ d, k = 2*d ∧ GeneratedByVacuum a i x (AnnularWords.writheShift d) :=
  (r.rankGenerated w h n (v.parity m g (g.val_accept (g.normalizedValues_val p)))).generated
    ⟨_, v, p⟩

lemma BaseRanks.generated_bare (r : BaseRanks g a T) (h : ShortAtDistinguishedBoundary m T)
    (l : VertexCharge.VertexModel.PointConfiguration) {k x} (p : x ∈ g.normalizedValues
        (vertexSite P .bare i) 0 (l.ribbon.place T.base) k) :
    (a.actionLocalization.localizedHull.vertices i).DiagonalRetract
      ((a.actionLocalization.localizeHull.vertices i).obj x)
      (a.actionLocalization.localizedHull.vertexVacuum i) ∧
      (k = 0 → GeneratedByVacuum a i x 0) := by
  obtain ⟨d, rfl, c⟩ := r.generated w h ⟨_, rfl, rfl⟩ p
  refine ⟨c.diagonalRetract (add_neg_cancel _), fun e => ?_⟩
  obtain rfl : d = 0 := by omega
  exact c

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

/-! ## Entering the vertex -/

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

abbrev bareHull (F : Skein.TangleOperad.PerfectAction H R) (M : Manifold.Collars.CollaredPiece 2) :=
  F.action.nil .bare M

abbrev vacuum (F : Skein.TangleOperad.PerfectAction H R) (M : Manifold.Collars.CollaredPiece 2) :
    bareHull F M :=
  F.action.objectOfBasedTangle emptyTangle

abbrev torusModelCylinder := AnnularWords.models.torus.cylinder

abbrev TorusHull (F : Skein.TangleOperad.PerfectAction H R) := bareHull F torusModelCylinder

abbrev PantsHull (F : Skein.TangleOperad.PerfectAction H R) := bareHull F pantsProductChart.cylinder

abbrev TubeHull (F : Skein.TangleOperad.PerfectAction H R) := bareHull F Skein.SolidTorus.annulusCylinder

abbrev VertexHull (F : Skein.TangleOperad.PerfectAction H R) (P : SeamDecomposition r) (i : Seam) :=
  bareHull F (VertexCharge.piece P i)

abbrev sleeveAction (i : Seam) : TorusHull F ⥤ₕ PantsHull F :=
  K.unaryClass R.emptyBoundaryOps .bare _ _ (sleeve i).run.toCylinderPlacement

variable (T : VertexCharge.SeamModel P i)

abbrev pairedAction (j : VertexCharge.Label) :
    Morita.BundledCategory.Bifunctor (TorusHull F) (TorusHull F) (PantsHull F) :=
  K.binaryClass R.emptyBoundaryOps .bare _ _ _ (pairedPlacement T j).toCylinderPlacement

abbrev insertAtLeg (m : PlacementData AnnularWords.models P) (d : IncidentSlots i) :
    Morita.BundledCategory.Bifunctor (VertexHull F P i) (TorusHull F) (VertexHull F P i) :=
  K.binaryClass R.emptyBoundaryOps .bare _ _ _ (m.split d)

structure LegCompatibility (m : PlacementData AnnularWords.models P)
    (Q : PantsHull F ⥤ₕ VertexHull F P i) :
    Prop where
  free (d : IncidentSlots i) (s z : (TorusHull F).EndClass) :
    Q.mapEndClass ((pairedAction K T (T.freeBoundaries d).val).mapEndClass₂ s z) =
      (insertAtLeg K m d).mapEndClass₂ (Q.mapEndClass ((sleeveAction K i).mapEndClass s)) z
  cone (h : VertexCharge.cable i = true) (x : TorusHull F)
      (z : Morita.DegreeZeroEnd (TorusHull F).underlying (vacuum F torusModelCylinder)) :
    ∃ c : ℂ,
      Q.mapEndClass (((pairedAction K T none).right x).mapEndClass ((TorusHull F).classOf z)) =
      (VertexHull F P i).classOf (x := Q.obj ((sleeveAction K i).obj x)) (algebraMap ℂ _ c)

open Skein.TangleOperad Skein.TangleOperad.LabeledPlacements

lemma pairedAction_blank (j : VertexCharge.Label) (s : (TorusHull F).EndClass) :
    (pairedAction K T j).mapEndClass₂ s ((TorusHull F).idClass (vacuum F torusModelCylinder)) =
      (sleeveAction K i).mapEndClass s := by
  refine RealizesInsertion.det (P := K) (.binaryClass _ _ _ _ _ (.single ..) (.rest ..))
    (.unaryClass _ _ _ _ (.single ..)) ?_
  rw [map_zero, add_zero]
  rfl

abbrev emptyInsertion : PantsHull F ⥤ₕ VertexHull F P i :=
  K.unaryClass R.emptyBoundaryOps .bare _ _ (intoVertex T)

def ShortLegs (m : PlacementData AnnularWords.models P) (i : Seam) : Prop :=
  ∀ d : IncidentSlots i, VertexCharge.SeamModel.SupportedInCollar d (m.split d).l

variable {m : PlacementData AnnularWords.models P}

lemma free_walk (h : ShortLegs m i) (Q : PantsHull F ⥤ₕ VertexHull F P i)
    (u : F.action.LabeledPlacements .bare (VertexCharge.piece P i))
    (c : ∀ d : IncidentSlots i, send (m.split d).l u = u)
    (step : ∀ t a, RealizesInsertion K t a → RealizesInsertion K (Q.mapEndClass t)
        (send (intoVertex T) a + u))
    (d : IncidentSlots i) (s z : (TorusHull F).EndClass) :
    Q.mapEndClass ((pairedAction K T (T.freeBoundaries d).val).mapEndClass₂ s z) =
      (insertAtLeg K m d).mapEndClass₂ (Q.mapEndClass ((sleeveAction K i).mapEndClass s)) z := by
  refine RealizesInsertion.det (P := K) (step _ _ (.binaryClass _ _ _ _ _ (.single ..)
        (.single ..)))
    (.binaryClass _ _ _ _ _ (step _ _ (.unaryClass _ _ _ _ (.single ..))) (.single ..)) ?_
  simp only [map_add, c, send_point]
  have f : ((sleeve i).run.toCylinderPlacement.comp (intoVertex T)).comp (m.split d).l =
      (sleeve i).run.toCylinderPlacement.comp (intoVertex T) := by
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext x; exact sleeve_clear T (h d) x
  have b :
      (pairedPlacement T (T.freeBoundaries d).val).toCylinderPlacement.r.comp (intoVertex T) =
        (m.split d).r := by
    change (legRegion T (T.freeBoundaries d).val).run.toCylinderPlacement.comp (intoVertex T) = _
    rw [legRegion_free]
    exact freeCuff_bridge T m d
  rw [add_right_comm]
  exact congrArg₂ (fun v w : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside
      (VertexCharge.piece P i).inside =>
    point _ v s + u + point _ w z) f.symm b

lemma empty_free (h : ShortLegs m i) (d : IncidentSlots i) (s z : (TorusHull F).EndClass) :
    (emptyInsertion K T).mapEndClass ((pairedAction K T (T.freeBoundaries d).val).mapEndClass₂ s
        z) =
      (insertAtLeg K m d).mapEndClass₂ ((emptyInsertion K T).mapEndClass
          ((sleeveAction K i).mapEndClass s)) z := by
  apply free_walk K T h _ 0 (fun _ => map_zero _)
  intro t a p
  rw [add_zero]
  exact .unaryClass _ _ _ _ p

variable (h : VertexCharge.cable i = true)

abbrev filledInsertion (y : TubeHull F) : PantsHull F ⥤ₕ VertexHull F P i :=
  (K.binaryClass R.emptyBoundaryOps .bare _ Skein.SolidTorus.annulusCylinder _ (joined T h)).left y

lemma realizes_combined_insertion (y : TubeHull F) (t a) (p : RealizesInsertion K t a) :
    RealizesInsertion K ((filledInsertion K T h y).mapEndClass t)
      (send (intoVertex T) a + point _ (core T h) ((TubeHull F).idClass y)) := by
  rw [filledInsertion, Morita.BundledCategory.QuasiFunctor.mapEndClass_left]
  have q :=
    RealizesInsertion.binaryClass R.emptyBoundaryOps pantsProductChart.cylinder Skein.SolidTorus.annulusCylinder
      (VertexCharge.piece P i) (joined T h)
    p (.single K ((TubeHull F).idClass y))
  rw [send_point] at q
  exact q

lemma full_free (l : ShortLegs m i) (y : TubeHull F) (d : IncidentSlots i)
    (s z : (TorusHull F).EndClass) :
    (filledInsertion K T h y).mapEndClass ((pairedAction K T (T.freeBoundaries d).val).mapEndClass₂
        s z) =
      (insertAtLeg K m d).mapEndClass₂ ((filledInsertion K T h y).mapEndClass
          ((sleeveAction K i).mapEndClass s)) z := by
  refine free_walk K T l _ _ ?_ (realizes_combined_insertion K T h y) ..
  intro d
  have e : (core T h).comp (m.split d).l = core T h := by
    apply Manifold.Collars.OrientedEmbedding.ext_fun; funext x; exact core_clear T h (l d) x
  rw [send_point, e]

lemma full_empty (t) :
    (filledInsertion K T h (vacuum F Skein.SolidTorus.annulusCylinder)).mapEndClass t =
      (emptyInsertion K T).mapEndClass t := by
  rw [filledInsertion, Morita.BundledCategory.QuasiFunctor.mapEndClass_left]
  refine RealizesInsertion.det (P := K) (.binaryClass _ _ _ _ _ (.single ..) (.rest ..))
    (.unaryClass _ _ _ _ (.single ..)) ?_
  rw [map_zero, add_zero]
  rfl

end Geometry.ExoticSphere.Charge.VerticalFiber

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open Skein.TangleOperad Skein.TangleOperad.LabeledPlacements

variable (T : VertexCharge.SeamModel P i) (h : VertexCharge.cable i = true)

abbrev shrinkTube : TubeHull F ⥤ₕ TubeHull F := K.unaryClass R.emptyBoundaryOps .bare _ _ innerTube

abbrev nestedAction : Morita.BundledCategory.Bifunctor (TorusHull F) (TubeHull F) (TubeHull F) :=
  K.binaryClass R.emptyBoundaryOps .bare _ _ _ nestedPlacement

abbrev tube : TubeHull F ⥤ₕ VertexHull F P i :=
  K.unaryClass R.emptyBoundaryOps .bare _ _ (fillingEmbedding T h)

abbrev shrinkTwice (y : TubeHull F) := (shrinkTube K).obj ((shrinkTube K).obj y)

abbrev layer (x : TorusHull F) (y : TubeHull F) := (nestedAction K).obj₂ x (shrinkTwice K y)

variable (y : TubeHull F)

abbrev middle := (nestedAction K).left ((shrinkTube K).obj y)

lemma nestedAction_blank (s : (TubeHull F).EndClass) :
    (nestedAction K).mapEndClass₂ ((TorusHull F).idClass (vacuum F torusModelCylinder)) s =
      (shrinkTube K).mapEndClass s := by
  refine RealizesInsertion.det (P := K) (.binaryClass _ _ _ _ _ (.rest ..) (.single ..))
    (.unaryClass _ _ _ _ (.single ..)) ?_
  rw [map_zero, zero_add]
  rfl

lemma middle_blank :
    (middle K y).mapEndClass ((TorusHull F).idClass (vacuum F torusModelCylinder)) =
      (TubeHull F).idClass (shrinkTwice K y) := by
  rw [middle, Morita.BundledCategory.QuasiFunctor.mapEndClass_left, nestedAction_blank,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass]

lemma legRegion_tube (s z : (TorusHull F).EndClass) :
    (filledInsertion K T h y).mapEndClass ((pairedAction K T none).mapEndClass₂ s z) =
      (tube K T h).mapEndClass ((nestedAction K).mapEndClass₂ s ((middle K y).mapEndClass z)) := by
  rw [middle, (nestedAction K).mapEndClass_left ((shrinkTube K).obj y),
      ← (shrinkTube K).mapEndClass_idClass y]
  refine RealizesInsertion.det (P := K)
    (realizes_combined_insertion K T h y _ _ (.binaryClass _ _ _ _ _ (.single ..) (.single ..)))
    (.unaryClass _ _ _ _ (.binaryClass _ _ _ _ _ (.single ..)
      (.binaryClass _ _ _ _ _ (.single ..) (.unaryClass _ _ _ _ (.single ..))))) ?_
  simp only [map_add, send_point]
  rw [← add_assoc]
  have e : outerTube.comp (innerTube.comp (fillingEmbedding T h)) =
      (pairedPlacement T none).toCylinderPlacement.r.comp (intoVertex T) := by
    change _ = (legRegion T none).run.toCylinderPlacement.comp _
    rw [legRegion_innerCuff T h]
    exact fillingEmbedding_innerTube_outerTube T h
  exact congrArg₂
    (fun v w : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside (VertexCharge.piece P i).inside =>
      point _ v s + point _ w z + point _ (core T h) ((TubeHull F).idClass y))
    (fillingEmbedding_outerTube T h).symm e.symm

lemma sleeveAction_tube (s : (TorusHull F).EndClass) :
    (filledInsertion K T h y).mapEndClass ((sleeveAction K i).mapEndClass s) =
      (tube K T h).mapEndClass (((nestedAction K).left (shrinkTwice K y)).mapEndClass s) := by
  rw [← pairedAction_blank K T none, legRegion_tube, middle_blank,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_left]

lemma like_layer (x : TorusHull F) :
    (VertexHull F P i).Isomorphic ((filledInsertion K T h y).obj ((sleeveAction K i).obj x))
      ((tube K T h).obj (layer K x y)) := by
  have c := sleeveAction_tube K T h y ((TorusHull F).idClass x)
  simp only [Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass] at c
  exact Morita.BundledCategory.idClass_eq_iff.mp c

variable {m : PlacementData AnnularWords.models P}

lemma full_legCompatible (l : ShortLegs m i) (p : (TubeHull F).ScalarEnd (shrinkTwice K y)) :
    LegCompatibility K T m (filledInsertion K T h y) := by
  refine ⟨full_free K T h l y, ?_⟩
  intro _ x z
  have o := middle_blank K y
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass,
      Morita.BundledCategory.idClass_eq_iff] at o
  obtain ⟨c, g⟩ := (p.isomorphic o.symm).scalar ((middle K y).mapEnd _ z)
  refine ⟨c, ?_⟩
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_right, legRegion_tube,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf, g,
      ← Morita.BundledCategory.QuasiFunctor.mapEndClass_right]
  rw [← Morita.BundledCategory.scalarClass, Morita.BundledCategory.scalarClass_eq o,
      Morita.BundledCategory.QuasiFunctor.scalarClass,
      Morita.BundledCategory.QuasiFunctor.scalarClass]
  exact Morita.BundledCategory.scalarClass_eq (like_layer K T h y x).symm c

lemma vac_unary (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (bareHull F N).Isomorphic ((K.unaryClass R.emptyBoundaryOps .bare M N e).obj (vacuum F M))
      (vacuum F N) := by
  apply Morita.BundledCategory.idClass_eq_iff.mp
  rw [← Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass]
  exact RealizesInsertion.det (P := K) (.unaryClass _ _ _ _ (.rest ..)) (.rest ..) (map_zero _)

lemma vac_shrinkTwice :
    (TubeHull F).Isomorphic (shrinkTwice K (vacuum F Skein.SolidTorus.annulusCylinder)) (vacuum F Skein.SolidTorus.annulusCylinder) :=
  let q := vac_unary K Skein.SolidTorus.annulusCylinder Skein.SolidTorus.annulusCylinder innerTube
  (q.map (shrinkTube K)).trans q

lemma empty_legCompatible (l : ShortLegs m i) (p : (TubeHull F).ScalarEnd
      (vacuum F Skein.SolidTorus.annulusCylinder)) :
    LegCompatibility K T m (emptyInsertion K T) := by
  refine ⟨empty_free K T l, ?_⟩
  intro h x z
  obtain ⟨c, g⟩ := (full_legCompatible K T h _ l (p.isomorphic (vac_shrinkTwice K).symm)).cone h x z
  have d := full_empty K T h ((PantsHull F).idClass ((sleeveAction K i).obj x))
  rw [Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass,
      Morita.BundledCategory.QuasiFunctor.mapEndClass_idClass,
      Morita.BundledCategory.idClass_eq_iff] at d
  refine ⟨c, ?_⟩
  rw [← full_empty K T h, g]
  exact Morita.BundledCategory.scalarClass_eq d c

def FactorsOnSleeve (i : Seam) (Q : PantsHull F ⥤ₕ VertexHull F P i) (x : TorusHull F) : Prop :=
  ∀ z : Morita.DegreeZeroEnd (TorusHull F).underlying x,
    (VertexHull F P i).ScalarModuloIdeal (vacuum F (VertexCharge.piece P i))
      (Q.mapEnd _ ((sleeveAction K i).mapEnd _ z))

lemma full_inside (x : TorusHull F)
    (s : ∀ u : Morita.DegreeZeroEnd (TubeHull F).underlying (layer K x y),
        (TubeHull F).ScalarModuloIdeal (vacuum F Skein.SolidTorus.annulusCylinder) u) :
    FactorsOnSleeve K i (filledInsertion K T h y) x := by
  intro z
  have a := (s (((nestedAction K).left (shrinkTwice K y)).mapEnd x z)).map (tube K T h)
  have n := sleeveAction_tube K T h y ((TorusHull F).classOf z)
  simp only [Morita.BundledCategory.QuasiFunctor.mapEndClass_classOf] at n
  exact (a.classOf n.symm).trans (vac_unary K _ _ _).retractOfCopies

end Geometry.ExoticSphere.Charge.VerticalFiber
end

/-! A red core y, weight -2, has only scalar endomorphisms, by the `ParallelEvaluation`. -/

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

variable (g : MixedEvaluation F.action)

lemma placement_mem_eval (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    {a n x} (p : x ∈ g.normalizedValues (Skein.TangleOperad.Color.empty .bare M) 0 a n) :
    (K.unaryClass R.emptyBoundaryOps .bare M N e).obj x ∈ g.normalizedValues
      (Skein.TangleOperad.Color.empty .bare N) 0 (a.place e) n := by
  obtain ⟨k, d⟩ := R.emptyBoundaryOps.unary_supported .bare M N e
  have u := g.normalizedValues_uno _ d p
  rw [k] at u
  exact u

private local instance : T2Space AnnularDomain.inside.X := AnnularDomain.inside.hausdorff

lemma pants_twice_free : NoTwoTorsion AnnularDomain.inside.X :=
  VertexCharge.twiceFree_of_coords chargeIso

abbrev negativePair := g.val AnnularUnit (chargeIso.symm (-2)) (Ribbon.empty _)

lemma shrinkTube_negativePair {y} (h : y ∈ negativePair g) :
    (shrinkTube K).obj y ∈ negativePair g := by
  obtain ⟨k, d⟩ := R.emptyBoundaryOps.unary_supported .bare AnnularDomain AnnularDomain innerTube
  have u := g.val_uno _ d h
  have e : pushCharge innerTube (chargeIso.symm (-2)) = chargeIso.symm (-2) :=
    innerTube_weight _
  rw [k, e, Ribbon.place_empty] at u
  exact u

open AnnularWords Annulus.SimpleObjects

lemma power_scalar_endomorphisms (k : AnnularModelAt R b models .bare) (c : HighestWeight .bare)
    (p : c.symmetricDegree ≤ 1) :
    (TubeHull F).ScalarEnd ((k.simpleSystem H).power c) :=
  Morita.BundledCategory.ScalarEnd.isomorphic ((k.simpleSystem H).scalar c)
    ((k.simpleSystem H).like_small c p)

lemma vac_scalarEnd (k : AnnularModelAt R b models .bare) :
    (TubeHull F).ScalarEnd (vacuum F AnnularDomain) :=
  Morita.BundledCategory.ScalarEnd.isomorphic ((k.simpleSystem H).scalar .nil)
    (k.simpleSystem H).simple_nil

lemma exists_negative_pair {k : AnnularModelAt R b models .bare} (oven : ParallelEvaluation F g k) :
    (negativePair g).Nonempty ∧ ∀ y ∈ negativePair g, (TubeHull F).ScalarEnd y := by
  let c := HighestWeight.bare 0 (-1)
  have h : (k.simpleSystem H).power c ∈ negativePair g := by
    have w := oven c _ .empty
    rw [Ribbon.place_empty] at w
    exact w
  refine ⟨⟨_, h⟩, fun y p => ?_⟩
  obtain ⟨_, ⟨t⟩⟩ := g.val_bare pants_twice_free h p
  exact (power_scalar_endomorphisms k c (Nat.zero_le _)).of_isomorphic t

private lemma empty_right {M : Manifold.Collars.CollaredPiece 2} (a b : Ribbon (Inner M)) {d}
    (e : b = Ribbon.empty _) : a.union b d = a := by
  subst b
  apply Ribbon.graph_inj
  rw [Ribbon.graph_union, Ribbon.graph_empty, Set.union_empty]

lemma layer_has_weight_zero {a x} (p : x ∈ g.val (slotSite .bare)
      (VertexCharge.torusBandChargeClass.symm firstSlope) a)
    {y} (q : y ∈ negativePair g) :
    layer K x y ∈ g.val AnnularUnit 0 (a.place outerTube) := by
  obtain ⟨l, r, d⟩ :=
    R.emptyBoundaryOps.binary_supported .bare torusModelCylinder AnnularDomain AnnularDomain nestedPlacement
  have w := g.val_two _ d p (shrinkTube_negativePair K g (shrinkTube_negativePair K g q))
  have lwt :
      pushCharge nestedPlacement.l (VertexCharge.torusBandChargeClass.symm firstSlope) =
        chargeIso.symm 2 :=
    outerTube_weight
  have rwt : pushCharge nestedPlacement.r (chargeIso.symm (-2)) = chargeIso.symm (-2) :=
    innerTube_weight _
  rw [empty_right (M := AnnularDomain) _ _ (Ribbon.place_empty _), l, r, lwt, rwt, map_neg,
      add_neg_cancel] at w
  exact w

lemma exists_centered_layer {k : AnnularModelAt R b models .bare} (oven : ParallelEvaluation F g k)
    {a x} (p : x ∈ g.val (slotSite .bare) (VertexCharge.torusBandChargeClass.symm firstSlope) a)
    (n : (g.normalizedValues AnnularUnit 0 (a.place outerTube) 0).Nonempty) :
    ∃ y ∈ negativePair g, layer K x y ∈ g.normalizedValues AnnularUnit 0 (a.place outerTube) 0 := by
  obtain ⟨⟨y, q⟩, -⟩ := exists_negative_pair g oven
  obtain ⟨m, c⟩ := layer_has_weight_zero K g p q
  obtain ⟨_, n⟩ := n
  obtain ⟨d, e, -⟩ := g.normalizedValues_bare pants_twice_free c n
  let t := (F.action.shift AnnularUnit).iso (writheShift d) y
  refine ⟨_, g.val_shift q t, g.normalizedValues_shift c ?_ (e rfl)⟩
  exact ((t.map (shrinkTube K)).map (shrinkTube K)).map ((nestedAction K).right x)

end Geometry.ExoticSphere.Charge.VerticalFiber

/-! The input `RankBounds` is the pair/single algebra computation. -/

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

variable (g : MixedEvaluation F.action) (T : VertexCharge.SeamModel P i)
variable {m : PlacementData models P} (a : GeometricActions H R b m .bare)
variable (k : AnnularModelAt R b models .bare)

abbrev singleFiber := Word.letter true

variable (F) in
abbrev torusRibbon (w : Word .bare) : TorusHull F :=
  F.action.objectOfBasedTangle (torusConfig k w).boundaryLabel

structure RankBounds : Prop where
  pair {Q} : LegCompatibility K T m Q →
    (VertexHull F P i).Isomorphic (Q.obj (vacuum F pantsProductChart.cylinder)) (vacuum F (VertexCharge.piece P i)) →
    GeneratedByVacuum a i (Q.obj ((sleeveAction K i).obj (torusRibbon F k dualPair))) 0
  single {Q} : LegCompatibility K T m Q → FactorsOnSleeve K i Q (torusRibbon F k singleFiber) →
    GeneratedByVacuum a i (Q.obj ((sleeveAction K i).obj (torusRibbon F k singleFiber))) 0

lemma sleeveAction_rank {s : Skein.TorusSlopes.OrderedSlopes} (h : StraightStack s) :
    HasRank T s.framedSlopes.length
      ((s.link.place (sleeve i).run.toCylinderPlacement).place (intoVertex T)) := by
  obtain ⟨r, e, c⟩ := (sleeve i).regs h
  rw [CuffRegion.placement_eq_slide] at e
  rw [← Ribbon.place_then, sleeve_bridge, Ribbon.place_then, e]
  exact ⟨_, c, rfl⟩

lemma dualPair_fiberRepresentative :
    FiberRepresentative g T 2 ((emptyInsertion K T).obj ((sleeveAction K i).obj
          (torusRibbon F k dualPair))) 0 := by
  obtain ⟨_, hw⟩ := heights 2
  have v : StraightStack (fiberStack hw) := fiberStack_vert hw
  have p := along_eval g models.annulusInTorus R k.straight dualPair _ v (fiberStack_len hw)
  rw [dualPair_zero, show ((0, 0) : ℤ × ℤ) = 0 from rfl, map_zero] at p
  have r := sleeveAction_rank T v
  rw [fiberStack_len] at r
  exact ⟨_, r,
    placement_mem_eval K g pantsProductChart.cylinder _ _ (placement_mem_eval K g torusModelCylinder pantsProductChart.cylinder _ p)⟩

lemma layer_fiberRepresentative (h : VertexCharge.cable i = true) {x y} {s : Skein.TorusSlopes.OrderedSlopes}
    (v : StraightStack s)
    (p : layer K x y ∈ g.normalizedValues AnnularUnit 0 (s.link.place outerTube) 0) :
    FiberRepresentative g T s.framedSlopes.length ((filledInsertion K T h y).obj
        ((sleeveAction K i).obj x)) 0 := by
  have u := placement_mem_eval K g AnnularDomain (VertexCharge.piece P i) (fillingEmbedding T h) p
  rw [← Ribbon.place_then, fillingEmbedding_outerTube, Ribbon.place_then] at u
  exact ⟨_, sleeveAction_rank T v, g.normalizedValues_like u (like_layer K T h y x).symm⟩

abbrev singleFiberStack := OrderedSlopes.one (verticalFiber 0)

lemma singleFiber_vert : StraightStack singleFiberStack := by
  intro p m
  have e : p = verticalFiber 0 := List.mem_singleton.mp m
  rw [e]; exact .inl rfl

lemma singleFiber_val :
    torusRibbon F k singleFiber ∈ g.val (slotSite .bare)
      (VertexCharge.torusBandChargeClass.symm firstSlope) singleFiberStack.link := by
  have p := along_eval g models.annulusInTorus R k.straight singleFiber _ singleFiber_vert rfl
  rw [singleFiber, Word.weight_letter] at p
  exact g.normalizedValues_val p

variable {K T k a}

lemma RankBounds.dualPair_rankGenerated (v : RankBounds K T a k) (l : ShortLegs m i) :
    RankGenerated g a T 2 :=
  ⟨_, 0, dualPair_fiberRepresentative K g T k, v.pair (empty_legCompatible K T l (vac_scalarEnd k))
      (vac_unary K _ _ _)⟩

variable {g}

lemma RankBounds.baseRanks (v : RankBounds K T a k) (l : ShortLegs m i)
    (s : TwoStrandResolution g) (oven : ParallelEvaluation F g k) :
    BaseRanks g a T := by
  refine ⟨v.dualPair_rankGenerated g l, fun h => ?_⟩
  obtain ⟨p, hp, e⟩ := outerTube_layer (a := verticalFiber 0) rfl
  have u := vertical_centered k g s p hp
  unfold AnnularValues at u
  rw [← e] at u
  obtain ⟨y, q, w⟩ := exists_centered_layer K g oven (singleFiber_val g k) u.1
  refine ⟨_, 0, layer_fiberRepresentative K g T h singleFiber_vert w, v.single ?_ ?_⟩
  · exact full_legCompatible K T h y l ((exists_negative_pair g oven).2 _
        (shrinkTube_negativePair K g (shrinkTube_negativePair K g q)))
  · exact full_inside K T h y _ (u.2 _ w)

end Geometry.ExoticSphere.Charge.VerticalFiber

end

end OAI
