import OAI.Geometry.ExoticSphere.Western.DisjointCurveBound
import OAI.Geometry.ExoticSphere.Western.ThroughLinkDiagrams

/-!
Winding around the selected hole determines the peripheral decomposition and bounds both high
switches.
-/

/-! Closing on the two sides in orbit position, framing and occurrence. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.InitialSwitch
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PageCharts ThroughLinks ThroughLinks.ReturnArc

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k : Bool}
variable {A : PairedCharts k Z} {D : PageSection Z} {L : Ribbon W.toOpenManifold}
variable {s : ArcSystem (A.sectionCharts D).M k}

abbrev ResolvedLink (A : PairedCharts k Z) (D : PageSection Z)
    (s : ArcSystem (A.sectionCharts D).M k)
    (L : Ribbon W.toOpenManifold) :=
  SeparatedResolution (ReturnArc.throughLink (A.sectionCharts D) s) L (orbitAngle k)

namespace ResolvedLink

variable (o : ResolvedLink A D s L) (b : Bool)

def projectedClosure (_ : ResolvedLink A D s L) (b : Bool) := rawProjectedClosure (s.arc b)

def cappedSide (o : ResolvedLink A D s L) : (b : Bool) → CappedSide k (cut b) (rawAngle k b)
  | false => o.lowerSide
  | true => o.upperSide

def returnArc (_ : ResolvedLink A D s L) (b : Bool) := A.liftPoint b ∘ s.param b

def cap := (part k b).outerChart ∘ (o.cappedSide b).cap.arc

def run := concat (o.returnArc b) (o.cap b)

def closedReturn : LiftedCurve := o.run b '' seg

def ring : LiftedCurve := (part k b).outerChart '' (o.cappedSide b).extra

def sideLink : LiftedCurve :=
  o.closedReturn b ∪ o.ring b ∪ (s.peripherals.loopFamily A b).supportUnion

lemma right_endpoint : o.returnArc b 1 = o.cap b 0 := by
  rw [returnArc, cap, comp_apply, (s.arc b).right, comp_apply, (o.cappedSide b).cap.start]
  exact A.lift_tip b _ (ReturnArc.narrow (cut_small b))

lemma left_endpoint : o.returnArc b 0 = o.cap b 1 := by
  rw [returnArc, cap, comp_apply, (s.arc b).left, comp_apply, (o.cappedSide b).cap.finish]
  exact A.lift_tip b _ (ReturnArc.narrow (cut_small b))

lemma closedReturn_eq : o.closedReturn b = o.returnArc b '' seg ∪ o.cap b '' seg :=
  concat_image (o.right_endpoint b)

lemma run_projection : Prod.snd ∘ o.run b = (o.projectedClosure b).run (o.cappedSide b) :=
  concat_post _

lemma closedReturn_projection :
    (o.closedReturn b).projection = (o.projectedClosure b).closedReturn (o.cappedSide b) := by
  rw [LiftedCurve.projection, closedReturn, ← image_comp, o.run_projection]
  rfl

lemma ring_projection :
    (o.ring b).projection = (o.projectedClosure b).extraCircle (o.cappedSide b) := by
  rw [LiftedCurve.projection, ring, ← image_comp]
  rfl

lemma sideLink_eq : o.sideLink b =
    A.liftPoint b '' (s.param b '' seg) ∪
    ((part k b).outerChart '' (o.cappedSide b).trace) ∪
      (s.peripherals.loopFamily A b).supportUnion := by
  rw [sideLink, o.closedReturn_eq, returnArc, image_comp, union_assoc _ _ (o.ring b), cap,
      image_comp, ring, ← image_union]
  rfl

lemma image : (A.torusChart b).raw '' (o.sideLink b) =
    pagePoint (A.sectionCharts D) '' s.leg b ∪ (Z.seamChart '' (o.cappedSide b).trace) ∪
    ((A.torusChart b).raw '' (s.peripherals.loopFamily A b).supportUnion) := by

  rw [o.sideLink_eq, image_union, image_union, lift_image A D (s.arc b).regular.image_subset]
  congr 2
  rw [← image_comp]
  exact image_congr (fun p m => (A.torusChart b).seamChart p.1
    (ReturnArc.narrow ((o.cappedSide b).sub_slab (cut_small b) m)))

lemma support_eq :
    L.s = ((A.torusChart false).raw '' o.sideLink false ∪ (A.torusChart true).raw '' o.sideLink
        true) := by
  have iUnion_bool (f : Bool → Set W.X) : (⋃ b, f b) = f false ∪ f true := by ext; simp
  have e := s.peripherals.image A D
  rw [show D.zero = pagePoint (A.sectionCharts D) from rfl, iUnion_bool] at e
  rw [o.image, o.image, closure_set o, ReturnArc.ArcSystem.tail, image_union, image_union, ← e]
  unfold cappedSide
  ac_rfl

lemma mapsTo_support : MapsTo (A.torusChart b).raw (o.sideLink b) L.s := by
  rw [o.support_eq]
  refine image_subset_iff.mp ?_
  cases b
  · exact subset_union_left
  exact subset_union_right

def VerticalOnRight :=
  (ReturnArc.throughLink (A.sectionCharts D) s).Framing L o.upperSide.trace
    (ThroughLinks.vertical k)

lemma clear_trace (h : o.VerticalOnRight) :
    (ReturnArc.throughLink (A.sectionCharts D) s).Framing L (o.cappedSide b).trace
      (part k b).torusVelocity := by
  cases b
  · have : (part k false).torusVelocity = axis := by
      funext; simp [torusVelocity, pace, part, PuncturedDisk.coverDegree, side, axis]
    rw [this]
    exact o.lowerFrame
  · have : (part k true).torusVelocity = ThroughLinks.vertical k := by
      funext; rw [torusVelocity, pace, part_side, ite_eq_left rfl, one_smul]
      rw [part, ite_eq_left rfl, multiplicity_Q]; rfl
    rw [this]
    exact h

include o in
lemma returnArc_verticallyFramed :
    FrameAgrees (A.torusChart b) L (A.liftPoint b '' (s.param b '' seg)) := by
  refine lift_frameAgrees A D (a := verticalFraming k) rfl (s.arc b).regular.image_subset ?_ ?_
  · intro z m
    have u := (s.leg_eq b).subset (mem_image_of_mem _ m)
    have n := s.clean.sub u.2
    rw [← (A.sectionCharts D).M.height_map _ ((s.arc b).regular.image_subset m).1,
      pace, part_side]
    cases b
    · exact (verticalFraming k).left _ (((A.sectionCharts D).M.face_p n).mp u.1)
    exact (verticalFraming k).right _ (((A.sectionCharts D).M.face_q n).mp u.1)
  · intro p m
    exact closure_tail o p (.inl (by cases b; exact .inl m; exact .inr m))

lemma verticallyFramed (h : o.VerticalOnRight) : FrameAgrees (A.torusChart b) L (o.sideLink b) := by
  have l := s.peripherals.frameAgrees A D (a := verticalFraming k) rfl
    (fun p m => closure_tail o p (.inr m)) b

  rw [o.sideLink_eq]
  rintro _ ((m|⟨⟨a,t⟩,m,rfl⟩)|m)
  · exact o.returnArc_verticallyFramed b _ m
  · have n := ReturnArc.narrow ((o.cappedSide b).sub_slab (cut_small b) m)
    rw [(A.torusChart b).seamChart a n, (A.torusChart b).normalVector_seamChart a n]
    exact o.clear_trace b h _ m
  exact l _ m

lemma returnArc_smoothAt (t) (h : t ∈ seg) : SmoothAt R ambientCylinder (o.returnArc b) t :=
  (A.lift_smoothAt ((s.arc b).regular h)).comp ((s.arc b).smoothAt t h)

lemma spout_smoothAt (r : PuncturedDisk) {p} (m : p ∈ ThroughLinks.slab) :
    SmoothAt node ambientCylinder r.outerChart p :=
  smoothAt_of_preservesOrientation (r.positive_outerChart p.1 (ReturnArc.narrow m))

lemma cap_smoothAt (t) (h : t ∈ seg) : SmoothAt R ambientCylinder (o.cap b) t :=
  (spout_smoothAt _ ((o.cappedSide b).cap.maps (cut_small b) h)).comp
    ((o.cappedSide b).cap.smooth t h)

lemma run_projection_embeddedLoop : SimpleLoop (Prod.snd ∘ o.run b) := by
  rw [o.run_projection]; exact (o.projectedClosure b).embeddedLoop _

lemma run_embeddedLoop : SimpleLoop (o.run b) :=
  ⟨concat_continuous (fun _ h => (o.returnArc_smoothAt b _ h).continuous.continuousWithinAt)
    (fun _ h => (o.cap_smoothAt b _ h).continuous.continuousWithinAt) (o.right_endpoint b),
    by rw [run,concat_zero,concat_one,o.left_endpoint],
    fun _ x _ y e => (o.run_projection_embeddedLoop b).simple x y (congrArg Prod.snd e)⟩

lemma disk : (o.closedReturn b).projection ∪ (o.ring b).projection ⊆ (part k b).disk := by
  rw [o.closedReturn_projection, o.ring_projection]; exact (o.projectedClosure b).sub_disk _

lemma closedReturn_projectsSimply : ProjectedLoop (o.closedReturn b) := by
  refine (A.torusChart b).projectedLoop L (o.run_embeddedLoop b).continuous
    (o.run_embeddedLoop b).ends
    (o.run_projection_embeddedLoop b) (fun _ m => o.mapsTo_support b (.inl (.inl m)))
    (fun _ m => o.disk b (.inl (LiftedCurve.projection_mem m))) ?_

  rw [← closedReturn, o.closedReturn_eq]
  rintro _ (⟨t,m,rfl⟩ | ⟨t,m,rfl⟩)
  · exact ⟨o.returnArc b, t, m, rfl, fun _ u => .inl (mem_image_of_mem _ u),
      o.returnArc_smoothAt b _ m, (o.projectedClosure b).reed.embeddedArc.reg _ m⟩
  exact ⟨o.cap b, t, m, rfl, fun _ u => .inr (mem_image_of_mem _ u),
    o.cap_smoothAt b _ m, ((o.projectedClosure b).cap _).reg _ m⟩

lemma closedReturn_smoothJordanCurve :
    SmoothJordanCurve ((o.projectedClosure b).closedReturn (o.cappedSide b)) :=
  (o.closedReturn_projection b) ▸ (o.closedReturn_projectsSimply b).smoothJordanCurve

lemma ring_case : o.ring b = ∅ ∨
    ProjectedLoop (o.ring b) ∧ EnclosesBoundary (part k b) none (o.ring b).projection := by
  rcases (o.cappedSide b).state with e|⟨h,e⟩
  · simp [ring, e]
  right
  let f := (part k b).outerChart ∘ h.arc
  have eq : o.ring b = f '' seg := by rw [ring,e,← image_comp]
  have smooth (t) (m : t ∈ seg) : SmoothAt R ambientCylinder f t :=
    (spout_smoothAt _ (core_slab (h.inside m))).comp (h.smooth _ m)
  constructor
  · rw [eq]
    refine (A.torusChart b).projectedLoop L
      (fun _ m => (smooth _ m).continuous.continuousWithinAt)
      ?_ ((o.projectedClosure b).path_embeddedLoop h)
      (by rw [← eq]; exact fun _ m => o.mapsTo_support b (.inl (.inr m)))
      (by rw [← eq]; exact fun _ m => o.disk b (.inr (LiftedCurve.projection_mem m))) ?_

    · simpa [f] using congrArg (part k b).outerChart h.seam.eq_of_nhds
    · rintro _ ⟨t, m, rfl⟩
      exact ⟨f, t, m, rfl, fun _ u => mem_image_of_mem _ u,
        smooth _ m, (o.projectedClosure b).path_immersedArc h _ m⟩
  rw [o.ring_projection, ProjectedClosure.extraCircle, e, ← image_comp]
  exact (o.projectedClosure b).path_enclosesBoth h

lemma disjoint_holeNeighborhoods (i) :
    Disjoint ((o.closedReturn b).projection ∪ (o.ring b).projection)
      (Metric.ball ((part k b).hole i) s.peripherals.δ) := by
  rw [o.closedReturn_projection, o.ring_projection, ← ProjectedClosure.system,
      (o.projectedClosure b).system_eq]
  apply disjoint_left.mpr
  rintro _ (⟨t,m,rfl⟩|⟨p,m,rfl⟩) h
  · exact (s.avoidsHoles b i _ m).not_gt h
  exact ((part k b).norm_lt_two_of_mem_hole (Metric.ball_subset_ball s.peripherals.bound.2
        h)).not_ge
    ((by norm_num : (2 : ℝ) ≤ 9).trans
      ((o.projectedClosure b).collarMap_large ((o.cappedSide b).sub_slab (cut_small b) m)).le)

lemma encloses_peripherals (l : EnclosesBoundary (part k b) (some false)
      (o.closedReturn b).projection) :
    ∀ i ∈ (s.peripherals.loopFamily A b).leftComponents,
      ((s.peripherals.loopFamily A b).component i).projection ⊆ innerRegion
        (o.closedReturn b).projection :=
  fun i m => (s.peripherals.loopFamily_near A i m).trans
    (l.smoothJordanCurve.in_innerRegion (convex_ball _ _).isPreconnected
      (fun _ h t => disjoint_left.mp (o.disjoint_holeNeighborhoods b false) (.inl t) h)
      ⟨_, Metric.mem_ball_self s.peripherals.bound.1, l.base⟩)

lemma level_small : o.level ∈ Icc (-1 : ℝ) 1 := abs_le.mp (o.bound.trans (by norm_num))

lemma union_projection (s t : LiftedCurve) :
    LiftedCurve.projection (s ∪ t) = s.projection ∪ t.projection := image_union ..

lemma within : (o.sideLink b).projection ⊆ (part k b).truncatedDisk o.level := by
  rw [sideLink, union_projection, union_projection, o.closedReturn_projection, o.ring_projection,
      ← ProjectedClosure.system]

  refine union_subset ((o.projectedClosure b).within _ o.bound ?_)
    (s.peripherals.within A b (wide_of (ReturnArc.narrow o.level_small)))
  intro p m
  rw [orientHeight, orientHeight, part_side]
  cases b
  · exact o.lower _ m
  exact neg_lt_neg (o.upper _ m)

lemma exists_peripheralFamily (i) (l : EnclosesBoundary (part k b) (some i)
      (o.closedReturn b).projection) :
    ∃ F : LoopFamily (part k b), F.supportUnion = o.sideLink b ∧
      F.count = (s.peripherals.loopFamily A b).count + (if i then 0 else 1) ∧
      ((s.peripherals.loopFamily A b).Untwisted →
        (i = false → WindingRatio (part k b).left (o.closedReturn b) (-1)) → F.AtMostOneTwist) := by
  let E := s.peripherals.loopFamily A b
  have sep :
      Disjoint ((o.closedReturn b).projection ∪ (o.ring b).projection)
        E.supportUnion.projection := by
    apply disjoint_left.mpr
    intro z m h
    obtain ⟨j, g⟩ := mem_iUnion.mp (s.peripherals.supportUnion_near A b h)
    exact disjoint_left.mp (o.disjoint_holeNeighborhoods b j) m g
  have aux : ∃ G : LoopFamily (part k b), G.supportUnion = o.ring b ∪ E.supportUnion ∧
      G.count = E.count ∧ (E.Untwisted → G.Untwisted) ∧
      (i = false → ∀ j ∈ G.leftComponents, (G.component j).projection ⊆ innerRegion (o.closedReturn b).projection) := by
    rcases o.ring_case b with e|⟨u,r⟩
    · rw [e, empty_union]
      exact ⟨E, rfl, rfl, id, fun h => o.encloses_peripherals b (h ▸ l)⟩
    let v : BoundaryLoop (part k b) := ⟨_, _, u, r⟩
    have d : Disjoint v.projection E.supportUnion.projection := sep.mono_left subset_union_right
    have n : v.port ≠ some false := by simp [v]
    refine ⟨E.add v d,E.supportUnion_add d,by rw [E.count_add,ite_eq_right n,Nat.add_zero],

      fun f => E.untwisted_add d f (fun h => (n h).elim), ?_⟩
    exact fun h => E.leftComponents_add_of_port d n
      (P := fun w => w.projection ⊆ innerRegion (o.closedReturn b).projection) (o.encloses_peripherals b (h ▸ l))
  obtain ⟨G, eq, c, u, x⟩ := aux
  let v : BoundaryLoop (part k b) := ⟨_, _, o.closedReturn_projectsSimply b, l⟩
  have d : Disjoint v.projection G.supportUnion.projection := by
    change Disjoint (o.closedReturn b).projection _
    rw [eq, union_projection, disjoint_union_right]
    refine ⟨?_, sep.mono_left subset_union_left⟩
    rw [o.closedReturn_projection, o.ring_projection]
    exact (o.projectedClosure b).sep _
  refine ⟨G.add v d, ?_, ?_, fun f h => ?_⟩
  · rw [G.supportUnion_add, eq, ← union_assoc]; rfl
  · rw [G.count_add, c, show v.port = some i from rfl]
    cases i <;> rfl
  · cases i
    · exact G.atMostOneTwist_add d (u f) rfl (h rfl) (x rfl)
    · left; exact G.untwisted_add d (u f) (fun p => Bool.noConfusion (Option.some.inj p))

end ResolvedLink
end Western.InitialSwitch

set_option backward.isDefEq.respectTransparency false

namespace Western.InitialSwitch
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PageCharts ThroughLinks ThroughLinks.ReturnArc

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {k : Bool}
variable {A : PairedCharts k Z} {D : PageSection Z} {L : Ribbon W.toOpenManifold}
variable {s : ArcSystem (A.sectionCharts D).M k}

namespace ResolvedLink

variable (o : ResolvedLink A D s L)

lemma exists_leftFamily : ∃ F : LoopFamily leftProduct, F.supportUnion = o.sideLink false :=
  let ⟨i, l⟩ :=
    pageProjectedClosure_single (s.arc false) (s.returns false) (o.cappedSide false)
      (o.closedReturn_smoothJordanCurve false)
  let ⟨F, e, _⟩ := o.exists_peripheralFamily false i (by rw [o.closedReturn_projection]; exact l)
  ⟨F, e⟩

/-- t=true positive, false negative. -/
def halfTurn (t : Bool) : ℝ := if t then 1/2 else -1/2

def selectedCuff (k t : Bool) (E : Offsets) :=
  if t then ReturnArc.selectedCuff k E else !ReturnArc.selectedCuff k E

def returnWinding (t : Bool) : ℝ := if t then -1 else 1

variable {t : Bool}

def CapHalfTurn (t : Bool) := AngularChange (orbitAngle k ∘ o.upperSide.cap.arc) (halfTurn t)

lemma holeWinding (v : o.CapHalfTurn t) (i : Bool) :
    Winding ((rightModel k).hole i) ((o.projectedClosure true).run (o.cappedSide true))
      (if ResolvedLink.selectedCuff k t s.peripherals = i then returnWinding t else 0) := by
  have : (if ResolvedLink.selectedCuff k t s.peripherals = i then returnWinding t else 0) =
      (if i = ReturnArc.selectedCuff k s.peripherals then -1/2 else 1/2) + -halfTurn t := by
    unfold ResolvedLink.selectedCuff
    cases t <;> cases i <;> cases ReturnArc.selectedCuff k s.peripherals <;> norm_num [halfTurn, returnWinding]
  rw [this]
  exact rawProjectedClosure_wind s.profile _ v i

lemma enclosesSelectedHole (v : o.CapHalfTurn t) :
    EnclosesBoundary (rightModel k) (some (ResolvedLink.selectedCuff k t s.peripherals))
      (o.closedReturn true).projection := by
  refine ⟨(o.closedReturn_projectsSimply true).smoothJordanCurve, subset_union_left.trans
      (o.disk true), ?_⟩
  intro i
  rw [o.closedReturn_projection, ProjectedClosure.closedReturn, (o.holeWinding v i).mem_innerRegion
      ((o.projectedClosure true).embeddedLoop _) (o.closedReturn_smoothJordanCurve true)]
  have n : returnWinding t ≠ 0 := by cases t <;> norm_num [returnWinding]
  simp [n]

def NegativeFullTurn := AngularChange (xProj ∘ o.upperSide.cap.arc) (-1)

lemma winding_neg_one (c : k = true) (v : o.CapHalfTurn false) (f : o.NegativeFullTurn)
    (l : ResolvedLink.selectedCuff k false s.peripherals = false) :
    WindingRatio (rightModel k).left (o.closedReturn true) (-1) := by
  subst k
  refine WindingRatio.simpleLoop (o.run_embeddedLoop true) (d := 1) ?_ ?_
  · rw [o.run_projection]
    have h := o.holeWinding v false
    rw [ite_eq_left l] at h
    exact h

  rw [run, concat_post, show (-1 : ℝ)*1 = 0 + (-1) by norm_num]
  exact AngleChange.concat (angleChange_const 1) (winding_of_angularChange f)
    (congrArg Prod.fst (o.right_endpoint true))

lemma selectedCuff_odd (E : Offsets) (b : Bool) :
    Odd ((if b then (E.D (true, false)).ncard else 0) +
      if ResolvedLink.selectedCuff b b E then 0 else 1) := by
  cases b
  · exact ⟨0, rfl⟩
  simp [ResolvedLink.selectedCuff, ReturnArc.selectedCuff, selectedHole, Nat.odd_iff]
  split <;> omega

lemma hasPeripheralDecomposition (t : Bool) (v : o.CapHalfTurn t)
    (h : t ≠ k → o.VerticalOnRight ∧ (t = false → o.NegativeFullTurn)) :
    DecomposesIntoLoops A L := by
  obtain ⟨F, u⟩ := o.exists_leftFamily
  obtain ⟨G, w, n, g⟩ := o.exists_peripheralFamily true _ (o.enclosesSelectedHole v)
  refine ⟨o.level, o.level_small, F, G, ?_⟩
  erw [LoopFamily.Within, LoopFamily.Within, u, w]
  refine ⟨o.within false, o.within true, o.support_eq, ?_⟩
  by_cases e : t = k
  · subst t; right
    rw [n, s.peripherals.count]
    exact selectedCuff_odd _ _
  obtain ⟨p, f⟩ := h e
  left
  refine ⟨g (s.peripherals.free A) (fun l => ?_), o.verticallyFramed false p,
      o.verticallyFramed true p⟩
  cases t
  · exact o.winding_neg_one (by cases k; exact (e rfl).elim; rfl) v (f rfl) l
  cases k
  · simp [ResolvedLink.selectedCuff, ReturnArc.selectedCuff, selectedHole] at l
  exact (e rfl).elim

end ResolvedLink
end Western.InitialSwitch

namespace Western.InitialSwitch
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

theorem initialSwitch_bound (q : HasArcModels (A.sectionCharts D) r C)
    (h : Western.ThroughLinks.SwitchDiagrams k) (trade : PeripheralBound F g shows C A)
    (rate : ∀ a, r.evaluate a = g.normalizedValues (Skein.TangleOperad.Color.empty .lifted W) 0 a) :
    (q.inputs.twoIntersectionSystems h).headBound := by
  refine q.inputs.initialSwitch h (fun i u => ?_)
  obtain ⟨s, e⟩ := q.arcSystem i u
  rw [e]
  rintro L ⟨o, v, _⟩ n x price
  rw [rate] at price
  exact trade L (ResolvedLink.hasPeripheralDecomposition o k v (fun ne => (ne rfl).elim)) x
    ⟨n, price⟩

theorem highSwitch_bound (q : HasArcModels (A.sectionCharts D) r C)
    (h : Western.ThroughLinks.SwitchDiagrams k) (trade : PeripheralBound F g shows C A)
    (rate : ∀ a, r.evaluate a = g.normalizedValues (Skein.TangleOperad.Color.empty .lifted W) 0 a) :
    (q.inputs.twoIntersectionSystems h).tailBound := by
  refine q.inputs.highResolution h (fun i u => ?_)
  obtain ⟨s, e⟩ := q.arcSystem i u
  rw [e]
  rintro L ⟨o, p, v⟩ n x price
  rw [rate] at price
  refine trade L ?_ x ⟨n, price⟩
  rcases v with v | ⟨v,f,_⟩
  · exact ResolvedLink.hasPeripheralDecomposition o true v (fun _ => ⟨p, by simp⟩)
  exact ResolvedLink.hasPeripheralDecomposition o false v (fun _ => ⟨p, fun _ => f⟩)

end Western.InitialSwitch

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Western

theorem initial_high_switch_bound : ∀ k, (throughLinkDiagrams k).headBound := by
  have both (c : Bool) : (ThroughLinks.passages c).headBound :=
    InitialSwitch.initialSwitch_bound (ThroughLinks.returnArcModels c) (ThroughLinks.CrossingChart.switchDiagrams c)
      (DisjointCurves.peripheralBound_of_side c) (fun _ => rfl)
  intro k
  cases k
  · exact both false
  · exact both true

end Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Western

theorem high_switch_bound : ∀ k, (throughLinkDiagrams k).tailBound := by
  have both (c : Bool) : (ThroughLinks.passages c).tailBound :=
    InitialSwitch.highSwitch_bound (ThroughLinks.returnArcModels c) (ThroughLinks.CrossingChart.switchDiagrams c)
      (DisjointCurves.peripheralBound_of_side c) (fun _ => rfl)
  intro k
  cases k
  · exact both false
  · exact both true

end Western

end

end OAI.Geometry.ExoticSphere
