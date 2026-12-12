import OAI.Geometry.ExoticSphere.Western.DisjointCurveBound
import OAI.Geometry.ExoticSphere.Western.ThroughLinkDiagrams

/-!
A low switch has a representative disjoint from the node and inherits its bound.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.LowSwitch
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PageCharts ThroughLinks ThroughLinks.ReturnArc

variable {k b : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}
  {S : SectionCharts Z k}
variable {s : ArcSystem S.M k} {L : Ribbon W.toOpenManifold}

lemma imm_pageEmbedding {p} (m : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    ImmersionAt ComplexPlane W.toOpenManifold (pagePoint S) p :=
  (LocalDiffeoAt.immersionAt (S.mark.pos m).regular).comp (show ImmersionAt ComplexPlane
      (R.prod ComplexPlane) (fun z => (0, z)) p from
    ImmersionAt.of_comp localDiffeoAt_id.immersionAt ((smoothAt_const _).pair smoothAt_id) smoothAt_snd)

lemma clean_closure [BoundaryClassification] (a : CappedSide k (cut b) yProj)
    (occurs : MapsTo (pagePoint S)
      (S.M.map b '' ((pageProjectedClosure (s.arc b)).system a)) L.s) :
    EssentialMulticurve 3 (S.M.map b '' ((pageProjectedClosure (s.arc b)).system a)) := by
  let g := pageProjectedClosure (s.arc b)
  have sub : g.closedReturn a ∪ g.extraCircle a ⊆ twicePuncturedDisk := (pc_disk b) ▸ g.sub_disk a
  have t : g.closedReturn a ⊆ twicePuncturedDisk := subset_union_left.trans sub
  have hoop : SmoothJordanCurve (g.closedReturn a) := by
    obtain ⟨f, h, e⟩ :=
      (g.embeddedLoop a).occurs (a := L) (A := ComplexPlane) (f := pagePoint S ∘ S.M.map b)
      (fun z m => (imm_pageEmbedding (S.M.sub b (t m))).comp (LocalDiffeoAt.immersionAt (S.M.oriented b (t m)).regular))
      (((pagePoint_inj S).comp (S.M.inj b) (S.M.sub b)).mono t)
      (fun _ m => occurs (mem_image_of_mem _ (show _ ∈ g.system a from Or.inl m)))
    exact (show g.closedReturn a = _ from e) ▸ smoothJordanCurve_of_chunk h
  obtain ⟨i, p⟩ := pageProjectedClosure_single _ (s.returns b) a hoop
  rw [ProjectedClosure.system, image_union]
  rcases g.extraCircle_empty_or_enclosesBoth a with e|q
  · rw [e, image_empty, union_empty]; exact (p.essentialCurve S.M).essentialMulticurve

  refine (p.essentialCurve S.M).essentialMulticurve.union (q.essentialCurve S.M).essentialMulticurve
    (disjoint_left.mpr ?_)
  rintro _ ⟨z, h, rfl⟩ ⟨w, m, e⟩
  exact disjoint_left.mp (g.sep a) h ((S.M.inj b (sub (Or.inr m)) (t h) e) ▸ m)

def projectNode (S : SectionCharts Z k) (p : NodeCoordinates) := S.M.centralAnnulus (yProj p, p.2)

lemma projectNode_height (S : SectionCharts Z k) {p} (h : p ∈ ThroughLinks.slab) :
    S.M.height (projectNode S p) = p.2 := S.M.centralAnnulus_height _ (small_big h)

def sideCurves (S : SectionCharts Z k) (s : ArcSystem S.M k) {b}
    (a : CappedSide k (cut b) yProj) :=
  s.leg b ∪ projectNode S '' a.trace

lemma sideCurves_eq (S : SectionCharts Z k) (s : ArcSystem S.M k) {b}
    (a : CappedSide k (cut b) yProj) :
    sideCurves S s a = S.M.map b '' ((pageProjectedClosure (s.arc b)).system a) := by
  rw [ProjectedClosure.system_eq, image_union, sideCurves]
  congr 1
  rw [← image_comp]
  exact (image_congr (fun _ m => (S.M.map_annulusCoords _ _
    (small_big (a.sub_slab (cut_small b) m))).symm))

lemma disjoint_peripherals (S : SectionCharts Z k) (s : ArcSystem S.M k) {b}
    (a : CappedSide k (cut b) yProj) :
    Disjoint (sideCurves S s a) (s.peripherals.page S.M) := by
  rw [sideCurves, s.leg_eq]
  apply disjoint_left.mpr
  rintro _ (⟨_,h⟩|⟨p,h,rfl⟩) m
  · exact disjoint_left.mp s.sep h m
  exact s.peripherals.page_far S.M m (by
    rw [projectNode_height S (a.sub_slab (cut_small b) h)]
    exact small_big (a.sub_slab (cut_small b) h))

lemma exists_zeroIntersectionRepresentative [BoundaryClassification]
    (h : (ReturnArc.throughLink S s).LowResolution L) :
    ∃ γ, ∃ p : EssentialMulticurve 3 γ, L = pageLink S (verticalFraming k) p.toMulticurve ∧
      minIntersections 3 S.M.centralClass (label 3 γ) = 0 := by
  obtain ⟨o, X, v, _⟩ := h
  let P := sideCurves S s (b := false) o.lowerSide
  let Q := sideCurves S s (b := true) o.upperSide
  have bound : o.level ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (lt_of_le_of_lt o.bound (by norm_num))
  have lower : ∀ z ∈ P, S.M.height z < o.level := by
    unfold P; rw [sideCurves, s.leg_eq]
    rintro z (⟨f,g⟩|⟨p,m,rfl⟩)
    · exact ((S.M.face_p (s.clean.sub g)).mp f).trans_lt bound.1
    rw [projectNode_height S (o.lowerSide_slab m)]
    exact o.lower p m
  have upper : ∀ z ∈ Q, o.level < S.M.height z := by
    unfold Q; rw [sideCurves, s.leg_eq]
    rintro z (⟨f,g⟩|⟨p,m,rfl⟩)
    · exact bound.2.trans_le ((S.M.face_q (s.clean.sub g)).mp f)
    rw [projectNode_height S (o.upperSide_slab m)]
    exact o.upper p m
  let γ := P ∪ Q ∪ s.peripherals.page S.M
  have repr : γ = s.tail ∪ projectNode S '' (o.lowerSide.trace ∪ o.upperSide.trace) := by
    unfold γ P Q sideCurves ArcSystem.tail
    rw [image_union]; ac_rfl

  have sub := union_subset o.lowerSide_slab o.upperSide_slab
  have set : pagePoint S '' γ = L.s := by
    rw [repr, image_union, closure_set o, ← image_union (f := Z.seamChart), ← image_comp]
    congr 1
    apply image_congr
    rintro ⟨⟨x, y⟩, t⟩ m
    obtain rfl : x = 1 := X _ m
    exact pagePoint_node S _ (small_big (sub m))
  have occurs : MapsTo (pagePoint S) γ L.s := image_subset_iff.mp set.subset
  have p : EssentialMulticurve 3 γ := by
    refine (.union (.union ?_ ?_ (disjoint_left.mpr fun z m n =>
      (lower z m).not_gt (upper z n))) s.cleanExtras
        (disjoint_union_left.mpr ⟨disjoint_peripherals .., disjoint_peripherals ..⟩))
    · rw [show P = _ from sideCurves_eq ..]
      exact clean_closure _ (by rw [← sideCurves_eq]; exact fun _ m => occurs (Or.inl (Or.inl m)))
    · rw [show Q = _ from sideCurves_eq ..]
      exact clean_closure _ (by rw [← sideCurves_eq]; exact fun _ m => occurs (Or.inl (Or.inr m)))
  refine ⟨γ, p, (Ribbon.ext ((pageLink_support ..).trans set) ?_).symm, ?_⟩
  · rw [pageLink_support]
    rintro _ ⟨z, m, rfl⟩
    rw [pageLink_framing _ _ _ m]
    rw [repr] at m
    rcases m with m|⟨⟨⟨x,y⟩,t⟩,m,rfl⟩
    · exact (closure_tail o z m).symm
    obtain rfl : x = 1 := X _ m
    rw [projectNode, pageFrame_node S _ (sub m), pagePoint_node S _ (small_big (sub m))]
    exact (m.elim (o.lowerSide_collarFraming _) (v _)).symm

  · have wide := small_big (Ioo_subset_Icc_self bound)
    rw [← S.M.centralCircle_centralClass wide]
    apply (S.M.centralCircle_essentialCurve wide).minIntersections_zero p.toMulticurve
    apply disjoint_left.mpr
    rintro z ⟨y, e : S.M.centralAnnulus (_, _) = _⟩ m
    have t := e ▸ S.M.centralAnnulus_height y wide
    rcases m with (m|m)|m
    · exact (lower _ m).ne t
    · exact (upper _ m).ne t.symm
    exact s.peripherals.page_far S.M m (by rwa [t])

end Western.LowSwitch

namespace Western.LowSwitch
open Decomposition Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap Skein.FramedCurve
open PageResolution Manifold.PlanarMulticurve PageFibration
open Annulus.MixedDiagrams PageCharts DisjointCurves ThroughLinks ThroughLinks.ReturnArc
open Skein.PhasedTangle hiding Fiber LocalPhases
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
variable {F : Skein.TangleOperad.PerfectAction H R} {g : MixedEvaluation F.action}
  {shows : ExchangeRealizable}
variable {top : MulticurveLabel 3 → pageCategory H R 3} {W : Manifold.Collars.CollaredPiece 2}
variable {C : PageBounds W (sheet top)}
variable {k : Bool} {Z : SeamCoordinates W.inside} {A : PairedCharts k Z} {D : PageSection Z}
variable {r : LinkEvaluation W (bareTheory F g shows)}

theorem lowSwitch_bound [BoundaryClassification] (q : HasArcModels (A.sectionCharts D) r C)
    (h : Western.ThroughLinks.SwitchDiagrams k) (trade : PeripheralBound F g shows C A)
    (rate : ∀ a, r.evaluate a = g.normalizedValues (Skein.TangleOperad.Color.empty .lifted W) 0 a) :
    (q.inputs.twoIntersectionSystems h).lowerBound := by
  refine q.inputs.lowSwitch h (fun i u => ?_)
  obtain ⟨s, e⟩ := q.arcSystem i u
  rw [e]
  intro L easy n x price
  obtain ⟨γ, p, rfl, z⟩ := exists_zeroIntersectionRepresentative easy
  rw [rate] at price
  exact trade.page D (verticalFraming k) p (by rw [z]) x ⟨n, price⟩

end Western.LowSwitch

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Western

theorem low_switch_bound : ∀ k, (throughLinkDiagrams k).lowerBound := by
  have both (c : Bool) : (ThroughLinks.passages c).lowerBound :=
    LowSwitch.lowSwitch_bound (ThroughLinks.returnArcModels c) (ThroughLinks.CrossingChart.switchDiagrams c)
      (DisjointCurves.peripheralBound_of_side c) (fun _ => rfl)
  intro k
  cases k
  · exact both false
  · exact both true

end Western

end

end OAI.Geometry.ExoticSphere
