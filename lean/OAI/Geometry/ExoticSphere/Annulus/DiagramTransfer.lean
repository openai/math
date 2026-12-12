import OAI.Geometry.ExoticSphere.Annulus.DottedInputs
import OAI.Geometry.ExoticSphere.Annulus.MixedPlacement
import OAI.Geometry.ExoticSphere.Disk.LocalRelations
import OAI.Geometry.ExoticSphere.Disk.StraightStrands

/-!
Transfer local evaluations through changes of filling, motion of a crossing and insertion into a
fixed exterior.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.label

open Disk.WritheRelations.Cluster

variable {F : Skein.TangleOperad} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
  {I J : Type}

abbrev crossingPort : InhabitedPort := ⟨doubleEndsBig, ⟨doubleBoundaryBig.line_direct.diskTangle⟩⟩

abbrev unitMarks (I : Type) := Σ _ : I, Unit

abbrev portMarks (I J : Type) := optionalFamily (unitMarks I) (fun _ : J => Unit)

abbrev entry : ∀ j, portMarks Unit J j → portMarks Bool J j :=
  extendOptional (fun _ => ⟨false, ()⟩) (fun _ => id)

abbrev rightMark : unitMarks Bool := ⟨true, ()⟩

lemma entry_bij : Bijective (fun a : Option (Sigma (portMarks Unit J)) =>
    a.elim (⟨none,rightMark⟩ : Sigma (portMarks Bool J)) (fun u => ⟨u.1,entry u.1 u.2⟩)) := by
  apply bijective_iff_has_inverse.mpr
  exact ⟨(fun
    | ⟨none,⟨true,()⟩⟩ => none
    | ⟨none,⟨false,()⟩⟩ => some ⟨none,⟨(),()⟩⟩
    | ⟨some j,_⟩ => some ⟨some j,()⟩),
    by rintro (_|⟨(_|j),_⟩) <;> rfl,
    by rintro ⟨(_|j),u⟩; rcases u with ⟨(_|_),_⟩ <;> rfl; rfl⟩

abbrev includeMark : Option (unitMarks Unit) → unitMarks Bool :=
  fun u => u.elim rightMark (fun _ => ⟨false, ()⟩)

lemma sprig_bit :
    ((Coloring.capCup.addCircle.reindex two).reindex includeMark).Similar
      ((Coloring.capCup.reindex one).addCircle) :=
  ⟨⟨.refl _, fun _ => rfl, fun _ => rfl,
    fun | none,_ => rfl | some _,_ => rfl⟩⟩

namespace DotEvaluation

variable (R : DotEvaluation F) (i : Skein.TangleOperad.Color h M)
variable [Finite J] {c : Chart M.inside.orientation} {tail : J → Chart M.inside.orientation}
  {w : Frame (Inner M)}

abbrev crossingLabels (x : (crossingPort.category F h).Dotted (unitMarks I)) :
    DottedInputs F h (optionalFamily crossingPort (capCupPorts J)) (portMarks I J) :=
  prepend crossingPort x (R.capCupLabels h J)

lemma crossingPort_step [Finite I] {p : I → AxialRescaling}
    (d : DistinguishedSlot c tail w) (t : MarkedFrame (subcharts c tail p) w) :
    ∃ x : (crossingPort.category F h).Dotted (unitMarks I),
      R.diskRules.Realizes doubleEndsBig (matching (straight_configuration d t))
        ((crossingPort.forgetLift F h).dotted x) 0 ∧
      R.substitutionValues i (optionalFamily c tail) w (R.crossingLabels x) =
        R.capCupValues i (subcharts c tail p) w ∧
      ∀ j, R.pinned i (optionalFamily c tail) w (R.crossingLabels x) ⟨none, ⟨j, ()⟩⟩ ↔
        R.pinnedCapCup i (subcharts c tail p) w (.inl j) := by
  have k := straight_configuration d t
  have s := straight d
  obtain ⟨f, u, e⟩ := GroupedSlots.case_op h (c := capCupPorts I) (B := crossingPort)
    (d := subcharts c tail p ∘ Sum.inl) (D := c) (w := w)
    k (fun _ _ _ => rfl)

  have g := R.realizes_groupedLabel _ _ f k e (fun _ => markedCapCupDiagram) (fun _ => markedCapCupDiagram_fits)
    (planar s k) (upright s k)
  have mt := supports_labels_of_transverseCut t
  have a := R.regroup_groupedLabel i mt
    (map_optionalFamily (map_index mt Sum.inr_injective) crossingPort c k.toTangle.boundaryGerm d.apart)
    u (R.capCupLabels h (I ⊕ J))
  exact ⟨_, g, a.1, fun j => a.2 ⟨none, ⟨j, ()⟩⟩⟩

lemma crossingPort_merge {p : Bool → AxialRescaling} (o : OrderedAxialRescaling p)
    (d : DistinguishedSlot c tail w) (l : MarkedFrame (subcharts c tail singleScale) w)
    (r : MarkedFrame (subcharts c tail p) w) :
    R.capCupValues i (subcharts c tail singleScale) w = R.capCupValues i (subcharts c tail p) w ∧
    R.pinnedCapCup i (subcharts c tail p) w (.inl true) ∧
    (R.pinnedCapCup i (subcharts c tail p) w (.inl false) →
      R.pinnedCapCup i (subcharts c tail singleScale) w (.inl ())) := by
  obtain ⟨x, px, fx, lx⟩ := R.crossingPort_step i d l
  obtain ⟨y, py, fy, ly⟩ := R.crossingPort_step i d r
  have s := straight d
  have bloom : x.AdmitsDelooping (y.reindexDots includeMark) :=
    AdmitsDelooping.of_map (R.ff crossingPort h)
      ((px.similar (single s _)).blooms
        (((py.similar (Cluster.pair s o _)).reindex includeMark).similar sprig_bit))

  have : ∀ j, Finite (portMarks Unit J j) := optionalFamily_finite _ _
  obtain ⟨eq, yes, pull⟩ := R.expansion i (d := optionalFamily c tail) (w := w)
    (x := R.crossingLabels x) (y := R.crossingLabels y) entry none rightMark entry_bij bloom
    (fun | none,e => (e rfl).elim | some _,_ => .refl _)
  rw [← fx, ← fy, ← ly, ← ly, ← lx]
  exact ⟨eq, yes, pull ⟨none, ⟨(), ()⟩⟩⟩

variable (cl : i.background.Closed) (q : Set (F.category i) → Prop)

def stationCondition (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) (u : Option I) : Prop :=
  ∀ (_ : Finite I), u.elim (q (R.capCupValues i d w)) (R.pinnedCapCup i d w)

lemma stationCondition_iff [Finite I] (d : I → Chart M.inside.orientation) (w : Frame (Inner M))
    (u : Option I) :
    R.stationCondition i q d w u ↔ u.elim (q (R.capCupValues i d w)) (R.pinnedCapCup i d w) :=
  ⟨fun p => p ‹_›, fun p _ => p⟩

def stationChartPredicate (cl : i.background.Closed) (q : Set (F.category i) → Prop) :
    ChartPredicate M.inside.orientation where
  predicate := R.stationCondition i q
  reindex e d w t u := by
    rw [stationCondition_iff, stationCondition_iff]
    obtain ⟨f, g⟩ :=
      R.regroup_index i (supports_labels_of_transverseCut t) e.bijective (R.capCupLabels h _)
    cases u with
    | none => exact iff_of_eq (congrArg q f)
    | some j => exact g ⟨j,()⟩
  chartEquivalence a u := by
    rw [stationCondition_iff, stationCondition_iff]
    obtain ⟨f, g⟩ := R.wiggle_regroup i cl a
    cases u with
    | none => exact iff_of_eq (congrArg q f)
    | some j => exact g ⟨j,()⟩
  merge o d l r := by
    simp only [stationCondition_iff]
    obtain ⟨e, g, k⟩ := R.crossingPort_merge i o d l r
    exact ⟨iff_of_eq (congrArg q e), g, k⟩

variable {m : ColoredLink (Inner M)}

lemma capCupValues_eq_of_completePresentations [Finite I]
    {d : I → Chart M.inside.orientation} {e : J → Chart M.inside.orientation} {v : Frame (Inner M)}
    (l : CompletePresentation m d v) (r : CompletePresentation m e w) :
    R.capCupValues i d v = R.capCupValues i e w := by
  by_cases cl : i.background.Closed
  · ext x
    have z := (R.stationChartPredicate i cl (x ∈ ·)).invariant l r
    exact ⟨fun p => z.mp (fun _ => p) ‹_›, fun p => z.mpr (fun _ => p) ‹_›⟩
  rw [R.capCupValues_empty i cl, R.capCupValues_empty i cl]

include cl in
lemma latched (m : ColoredLink (Inner M)) :
    ∃ (I : Type) (_ : Finite I) (d : I → Chart M.inside.orientation) (w : Frame (Inner M)),
      CompletePresentation m d w ∧ ∀ j, R.pinnedCapCup i d w j := by
  obtain ⟨I, fi, d, w, t, u⟩ := exists_completePresentation M.inside.orientation m
  exact ⟨I, fi, d, w, t, fun j => u (R.stationChartPredicate i cl (fun _ => True)) j fi⟩

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.label

namespace DotEvaluation

variable {F : Skein.TangleOperad} (R : DotEvaluation F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M)
variable {m n : ColoredLink (Inner M)}

def coloredValues (m : ColoredLink (Inner M)) : Set (F.category i) :=
  {x | ∃ (I : Type) (_ : Finite I)
    (d : I → Chart M.inside.orientation) (w : Frame (Inner M)),
    CompletePresentation m d w ∧ x ∈ R.capCupValues i d w}

lemma capCupValues_eq_coloredValues {I : Type} [Finite I]
    {d : I → Chart M.inside.orientation} {w : Frame (Inner M)}
    (t : CompletePresentation m d w) : R.capCupValues i d w = R.coloredValues i m := by
  ext x
  constructor
  · exact fun p => ⟨I,‹_›, d, w, t, p⟩
  · rintro ⟨J, f, c, v, u, p⟩
    rwa [R.capCupValues_eq_of_completePresentations i t u]

lemma coloredValues_move (g : ColoredLink.Isotopic m n) :
    R.coloredValues i m = R.coloredValues i n := by
  obtain ⟨I, f, d, w, t, -⟩ := exists_completePresentation M.inside.orientation m
  obtain ⟨c, v, s, r⟩ := t.transport_along_isotopy g
  rw [← R.capCupValues_eq_coloredValues i t, ← R.capCupValues_eq_coloredValues i s, R.capCupValues_eq_of_chartEquivalence i r]

lemma coloredValues_refl (m : ColoredLink (Inner M)) :
    ShiftCorrespondence i (R.coloredValues i m) (R.coloredValues i m) 0 := by
  obtain ⟨I, f, d, w, t, -⟩ := exists_completePresentation M.inside.orientation m
  rw [← R.capCupValues_eq_coloredValues i t]
  exact R.substitutionValues_refl i _ _ _

lemma coloredValues_like {x y} (p : x ∈ R.coloredValues i m) (e : (F.category i).Isomorphic x y) :
    y ∈ R.coloredValues i m := (R.coloredValues_refl i m e.some.change).mpr p

lemma coloredValues_ne :
    (R.coloredValues i m).Nonempty ↔ i.background.RealizedClosedWeight m.charge := by
  constructor
  · rintro ⟨_, I, f, d, w, t, cl, p, hp, -⟩
    obtain ⟨a, e⟩ :=
      ((supports_labels_of_transverseCut t.centeredPresentation.markedFrame).exists_iff
          i.background).mp ⟨p, hp⟩
    exact ⟨cl, a, by unfold DecoratedTangle.wt; rw [e, t.charge_eq]⟩
  · intro live
    obtain ⟨I, f, d, w, t, u⟩ := R.latched i live.closed m
    rw [← R.capCupValues_eq_coloredValues i t]
    have live' : i.background.RealizedClosedWeight (cohomologyClass _ w) := t.charge_eq.symm ▸ live
    obtain ⟨p, hp⟩ :=
      ((supports_labels_of_transverseCut t.centeredPresentation.markedFrame).exists_iff
          i.background).mpr
      (live'.exists_tangle_with_framing t.tidy)
    obtain ⟨x, k⟩ :=
      reduction_exists (x := R.readout i p (R.capCupLabels h I)) (F.closedUnderConesAndRetracts i)
      (fun | ⟨j,()⟩ => u j p hp)
    exact ⟨x, live.closed, p, hp, k⟩

lemma coloredValues_script {I : Type} [Finite I]
    {d : I → Chart M.inside.orientation} {w : Frame (Inner M)}
    (t : CompletePresentation m d w) :
    R.coloredValues i m = R.decompositionValue i (legal_chartPresentation t) :=
  (R.capCupValues_eq_coloredValues i t).symm

lemma coloredValues_still {w : Frame (Inner M)} (t : CompactFraming (Inner M) w) :
    R.coloredValues i (.blueLink w t) = R.decompositionValue i (legal_emptySlots _ t) := by
  rw [R.coloredValues_script i (completePresentation_azure M.inside.orientation t)]
  apply R.mirror i
  exact ⟨⟨.refl _, fun j => Empty.elim j⟩, fun _ _ => rfl⟩

lemma posts {s : DecoratedFrame M.inside.orientation} {d : Degree} (p : Presentation m s d) :
    ∃ g : s.Legal, ShiftCorrespondence i (R.coloredValues i m) (R.decompositionValue i g) d := by
  induction p with
  | ofCompletePresentation t =>
    exact ⟨legal_chartPresentation t, by rw [R.coloredValues_script i t]; exact R.decompositionValue_refl i _⟩
  | blueDegree w t =>
    exact ⟨legal_emptySlots _ t, by rw [R.coloredValues_still i t]; exact R.decompositionValue_refl i _⟩
  | regrade _ q ih =>
    obtain ⟨g, a⟩ := ih
    obtain ⟨k, b⟩ := R.shift_of_changePresentation i q g
    exact ⟨k, a.trans b⟩

lemma shiftByMoves {d : Degree} (p : GradedRelation M.inside.orientation m n d) :
    ShiftCorrespondence i (R.coloredValues i m) (R.coloredValues i n) d := by
  induction p with
  | meet l r mir =>
    obtain ⟨g, a⟩ := R.posts i l
    obtain ⟨k, b⟩ := R.posts i r
    rw [R.mirror i mir g k] at a
    exact (a.trans b.symm).cast (sub_eq_add_neg _ _).symm
  | move p => rw [R.coloredValues_move i p]; exact R.coloredValues_refl i _
  | refl m => exact R.coloredValues_refl i _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma coloredValues_blueOnly {w : Frame (Inner M)} (t : CompactFraming (Inner M) w)
    (x : F.category i) :
    x ∈ R.coloredValues i (.blueLink w t) ↔
      i.background.Closed ∧ ∃ a : DecoratedTangle i.background, a.tangle.w = w ∧
        (F.category i).Isomorphic (F.objectOfTangle i a) x := by
  have k := completePresentation_azure M.inside.orientation t
  rw [← R.capCupValues_eq_coloredValues i k]

  let c := capCupPorts Empty
  have g := supports_labels_of_transverseCut k.centeredPresentation.markedFrame
  obtain ⟨a, h⟩ := g.cutMatches h
  have val (p : SlotOp c i.background) :
      (R.readout i p (R.capCupLabels _ _)).Reduction (F.objectOfTangle i (p.insert a)) := by
    apply (Reduction.triv (R.readout i p (R.capCupLabels _ _))).identity
    change (F.category i).Isomorphic (F.insertion (portSites _ c) i p _) _
    convert R.diagramSystem.compatible_objects (portSites _ c) i p a using 2
  constructor
  · rintro ⟨cl, p, hp, n⟩
    exact ⟨cl, _, hp.hit h, (val p).isomorphic n⟩
  · rintro ⟨cl, v, e, l⟩
    obtain ⟨p, u, rfl⟩ := g.find h v e
    exact ⟨cl, p, u, (val p).identity l⟩

lemma coloredValues_bare (i : Skein.TangleOperad.Color .bare M) {x y} (p : x ∈ R.coloredValues i m)
    (q : y ∈ R.coloredValues i m) :
    (F.category i).Isomorphic x y := by
  obtain ⟨I, f, d, w, t, -⟩ := exists_completePresentation M.inside.orientation m
  rw [← R.capCupValues_eq_coloredValues i t] at p q
  obtain ⟨-, p, hp, n⟩ := p
  obtain ⟨-, q, hq, k⟩ := q
  rw [hp.bare_eq hq] at n
  exact n.isomorphic k

lemma coloredValues_erase (i : Skein.TangleOperad.Color .lifted M) {x}
    (v : x ∈ R.coloredValues i m) :
    (F.forgetPhase i).obj x ∈ R.coloredValues i.forgetPhase m := by
  obtain ⟨I, f, d, w, t, cl, p, hp, n⟩ := v
  rw [← R.capCupValues_eq_coloredValues _ t]
  refine ⟨cl, p.forget, ?_, ?_⟩
  · have e : p.forget.forget = p.forget := Insertion.unphased_ext (fun _ => rfl) rfl
    exact (show RepresentsSlots (p := port (capCupPorts I)) d w p.forget.forget from by rw [e]; exact hp)
  · have u := R.diagramSystem.erase_dotted (portSites _ (capCupPorts I)) i p (R.capCupLabels _ I)
    exact ((n.map (F.forgetPhase i)).diagonalRetract u.reducedIsomorphic).diagonalRetract
      ((R.diagramSystem.onMorphisms (portSites .bare (capCupPorts I)) i.forgetPhase p.forget).dotIsomorphic
        (fun _ => R.label_erase capCupPort markedCapCupDiagram markedCapCupDiagram_fits)).reducedIsomorphic

variable {J I : Type} [Finite J] [Finite I]
variable {N : J → Manifold.Collars.CollaredPiece 2}

abbrev evalOperation
    (b : ∀ j, Skein.TangleOperad.Color h (N j)) (p : Insertion (fun j => (b j).background)
        i.background)
    {K : J → Type} {r : ∀ j, K j → I} (s : InputPartition r)
    (q : ∀ j, SlotOp (capCupPorts (K j)) (b j).background) :
    SlotOp (capCupPorts I) i.background :=
  p.subst (portSignatures h (capCupPorts I)) s q

lemma heart_evalOperation
    (b : ∀ j, Skein.TangleOperad.Color h (N j)) (p : Insertion (fun j => (b j).background)
        i.background)
    {K : J → Type} [∀ j, Finite (K j)] {r : ∀ j, K j → I} (s : InputPartition r)
    (q : ∀ j, SlotOp (capCupPorts (K j)) (b j).background)
    {x : ∀ j, F.category (b j)}
    (t : ∀ j, (R.readout (b j) (q j) (R.capCupLabels h (K j))).Reduction (x j)) :
    (R.readout i (evalOperation i b p s q) (R.capCupLabels h I)).Reduction (F.insertion b i p x) :=
  ((R.diagramSystem.onMorphisms b i p).reduction t).diagonalRetract
    ((R.diagramSystem.subst_dotted b i p (portSites _ (capCupPorts I)) s q
          (R.capCupLabels h I)).symm.reducedIsomorphic.diagonalRetract
      (ReducedIsomorphic.reindexDots _ (s.marks _).bijective).inv)

omit [Finite J] in
lemma output_frame
    (b : ∀ j, Skein.TangleOperad.Color h (N j)) (p : Insertion (fun j => (b j).background)
        i.background)
    (g : p.SupportedOnImages) (a : ∀ j, DecoratedTangle (b j).background) :
    PlacedFrame p.placements (fun j => (a j).tangle.w) (p.insert a).tangle.w := by
  rw [p.underlying_insert]
  exact ⟨p.pull_insertRaw _, fun _ n => by_contradiction fun k => n (g _ _ k)⟩

lemma coloredValues_manifest
    (b : ∀ j, Skein.TangleOperad.Color h (N j)) (p : Insertion (fun j => (b j).background)
        i.background)
    (g : p.SupportedOnImages) (cl : i.background.Closed)
    {l : ∀ j, ColoredLink (Inner (N j))}
    (hl : PlacedPair p.placements l m)
    {x} (t : ∀ j, x j ∈ R.coloredValues (b j) (l j)) :
    F.insertion b i p x ∈ R.coloredValues i m := by
  obtain ⟨K, f, d, w, v, u, z, e⟩ := hl.exists_placed_presentation
  have vals (j) : x j ∈ R.capCupValues (b j) (d j) (w j) :=
    (R.capCupValues_eq_coloredValues _ (u j)).symm ▸ t j
  choose q prints heart using fun j => (vals j).2
  have s : InputPartition (fun j => (Sigma.mk j : K j → Sigma K)) := bijective_id
  change ∀ j, RealizesExterior (d j) (w j) (q j) at prints
  rw [← R.capCupValues_eq_coloredValues i z]
  refine ⟨cl, _, ?_, R.heart_evalOperation i b p s q heart⟩

  obtain ⟨a, ha⟩ := capCupPort.act h doubleBoundary.line_direct.diskTangle
  have hit (j) : ((q j).insert (fun _ => a)).tangle.w = w j :=
    (prints j).hit (cutMatches_of_transverseCut ha (u j).centeredPresentation.markedFrame)
  have h1 := output_frame i b p g (fun j => (q j).insert (fun _ => a))
  simp_rw [hit] at h1
  refine .of_hit ?_ (fun _ => a) (h1.unique e)
  funext ⟨j, k⟩
  dsimp only [evalOperation]
  rw [p.placements_subst, (prints j).target]
  exact Manifold.Collars.OrientedEmbedding.ext_fun rfl

lemma coloredValues_unique {x y}
    (hx : x ∈ R.coloredValues i m) (hy : y ∈ R.coloredValues i m) :
    ∃ v, IdentityPlacement i.background v ∧ (F.category i).Isomorphic (F.one i i v x) y := by
  obtain ⟨I, f, d, w, t, _, p, hp, n⟩ := hx
  rw [← R.capCupValues_eq_coloredValues i t] at hy
  obtain ⟨-, q, hq, k⟩ := hy
  obtain ⟨a, ha⟩ :=
    (supports_labels_of_transverseCut t.centeredPresentation.markedFrame).cutMatches h
  obtain ⟨v, g, e⟩ := (insertionSample_insertion
    (fun _ : Unit => Manifold.Collars.OrientedEmbedding.refl M.inside)
    (fun _ _ ne => False.elim (ne (Subsingleton.elim ..)))
    (fun _ => p.insert a) (q.insert a)
    (fun _ => by rw [hp.hit ha,hq.hit ha]; exact pullFrame_id ..)).exists

  have s : InputPartition (fun _ : Unit => @id I) :=
    ⟨fun | ⟨(),_⟩,⟨(),_⟩,rfl => rfl, fun j => ⟨⟨(),j⟩,rfl⟩⟩
  have eq : evalOperation i (fun _ => i) v s (fun _ => p) = q := by
    refine Insertion.insertionSample_ext ?_ a e
    funext j
    exact (v.placements_subst (portSignatures h (capCupPorts I)) s (fun _ => p) () j).trans
      (by rw [g, hp.target, hq.target]; exact Manifold.Collars.OrientedEmbedding.ext_fun rfl)
  have h1 := R.heart_evalOperation i (fun _ => i) v s (fun _ => p) (fun _ => n)
  rw [eq] at h1
  exact ⟨v, by unfold IdentityPlacement; rw [g]; rfl, h1.isomorphic k⟩

lemma blank_same
    {j k : Background h M} {p : Unary j k}
    (e : (p.placements ()).f = id) : p.SupportedOnImages :=
  fun _ x n => (n (mem_iUnion.mpr ⟨(), by rw [e]; exact ⟨x, rfl⟩⟩)).elim

lemma frame_same
    {j k : Background h M} {p : Unary j k}
    (e : (p.placements ()).f = id) (a : DecoratedTangle j) :
    (p.insert (fun _ => a)).tangle.w = a.tangle.w := by
  have g := p.pull_insertRaw (fun _ => a.tangle) ()
  rw [e, pullFrame_id] at g
  rw [p.underlying_insert]
  exact g

lemma coloredValues_same
    {j : Skein.TangleOperad.Color h M} {p : Unary j.background i.background}
    (cl : i.background.Closed)
    (e : (p.placements ()).f = id)
    {x} (hx : x ∈ R.coloredValues j m) :
    (R.diagramSystem.one j i p).obj x ∈ R.coloredValues i m :=
  R.coloredValues_manifest i (fun _ => j) p (blank_same e) cl
    (by
      have g := placedPair_place (Manifold.Collars.OrientedEmbedding.refl M.inside) m
      rw [ColoredLink.place_refl] at g
      rw [show p.placements = (fun _ => Manifold.Collars.OrientedEmbedding.refl M.inside) from funext (fun | () => Manifold.Collars.OrientedEmbedding.ext_fun e)]
      exact g)
    (fun _ => hx)

variable {u : Charge M.inside}

abbrev underlyingObject (u : Charge M.inside) (a : {a : DecoratedTangle i.background // a.wt =
        u}) :=
  F.objectOfTangle i a.val

abbrev HullAt (u : Charge M.inside) :=
  (F.category i).BuiltFrom (range (underlyingObject (F := F) i u))

lemma hull_same
    {j : Skein.TangleOperad.Color h M} {p : Unary j.background i.background}
    (e : (p.placements ()).f = id)
    {x} (hx : HullAt j u x) :
    HullAt i u ((R.diagramSystem.one j i p).obj x) := by
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map
    (R.diagramSystem.one j i p) hx ?_
  rintro _ ⟨⟨a, w⟩, rfl⟩
  have w' : (p.insert (fun _ => a)).wt = u := by
    unfold DecoratedTangle.wt; rw [frame_same e]; exact w
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨⟨_, w'⟩, rfl⟩)
    (R.diagramSystem.compatible_objects (fun _ => j) i p (fun _ => a)).symm

include R in
lemma hull_erase
    (i : Skein.TangleOperad.Color .lifted M) {x} (hx : HullAt i u x) :
    HullAt i.forgetPhase u ((F.forgetPhase i).obj x) := by
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map (F.forgetPhase i) hx ?_
  rintro _ ⟨⟨a, w⟩, rfl⟩
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
    (.of ⟨⟨a.forget, w⟩, rfl⟩)
    (R.diagramSystem.erase_actual i a).symm

include R in
lemma hull_lit (i : Skein.TangleOperad.Color .lifted M) (live : i.background.RealizedClosedWeight u)
    (x : F.category i) :
    HullAt i u x :=
  ((R.diagramSystem.generates i).builtFrom x).mono (by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, (a.realizedClosedWeight live.closed).unique live⟩, rfl⟩)

lemma coloredValues_hull {x} (hx : x ∈ R.coloredValues i m) :
    HullAt (F := F) i m.charge x := by
  have live := (R.coloredValues_ne i).mp ⟨_, hx⟩
  cases h with
  | lifted => exact R.hull_lit i live x
  | bare =>
    obtain ⟨cl, a, w⟩ := live
    let j := Skein.TangleOperad.Color.ofBackground (addBackground a.tangle)
    let b := addBackgroundDecoratedTangle a.tangle
    have l : j.background.RealizedClosedWeight m.charge := ⟨cl, b, w⟩
    obtain ⟨y, hy⟩ := (R.coloredValues_ne j).mpr l
    obtain ⟨p, e, -⟩ :=
      (insertionSample_insertion (fun _ : Unit => Manifold.Collars.OrientedEmbedding.refl M.inside)
      (fun _ _ n => (n (Subsingleton.elim ..)).elim)
      (fun _ => b.forget) a
      (fun _ => pullFrame_id ..)).exists
    have e' : (p.placements ()).f = id := by rw [e]; rfl
    have z := R.coloredValues_same i cl e' (R.coloredValues_erase j hy)
    exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
      (R.hull_same i e' (R.hull_erase j (R.hull_lit j l y)))
      (R.coloredValues_bare i z hx)

lemma coloredValues_build {x} (hx : x ∈ R.coloredValues i m) :
    (F.category i).GeneratedInDegrees (F.objectOfTangle i) (fun a _ => a.wt = m.charge) x := by
  have g := ((R.coloredValues_hull i hx).thick (F.closedUnderConesAndRetracts i)).build (F.shift i)
  clear hx
  induction g with
  | cell a d _ _ e => exact .cell a.val d a.prop _ e
  | zero _ e => exact .zero _ e
  | retract r _ ih => exact .retract r ih
  | ext t _ _ l r => exact .ext t l r

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.coloredValues DotEvaluation.label

namespace DotEvaluation

variable {F : Skein.TangleOperad} (R : DotEvaluation F) {M : Manifold.Collars.CollaredPiece 2}
  {h : PhaseMode} {i : Skein.TangleOperad.Color h M}
variable {w : Frame (Inner M)} {c : Chart M.inside.orientation}

variable {B : InhabitedPort} {p : Unary (B.sig h) i.background}

abbrev UnaryExterior (B : InhabitedPort) (c : Chart M.inside.orientation) (w : Frame (Inner M))
    (p : Unary (B.sig h) i.background) : Prop :=
  RealizesExterior (c := fun _ => B) (fun _ => c) w p

lemma unaryExterior (t : CompactFraming (Inner M) w) (j : Disk.Barrel.Tangle B.port (c.read w))
    (g : i.background.RealizedClosedWeight (cohomologyClass _ w)) :
    ∃ p : Unary (B.sig h) i.background, UnaryExterior B c w p :=
  let a : LocalPresentation (fun _ : Unit => B) (fun _ => c) w :=
    ⟨t, fun _ _ n => (n rfl).elim, fun _ => j.boundaryGerm⟩
  (a.exists_iff i.background).mpr (g.exists_tangle_with_framing t)

lemma unaryExterior_congr (s : UnaryExterior B c w p) {v}
    (e : EqOn w v (exterior (fun _ : Unit => c))) :
    UnaryExterior B c v p :=
  ⟨s.aim, fun a => (s.ext a).trans e⟩

abbrev slot (B : InhabitedPort) (i : Skein.TangleOperad.Color h M)
    (p : Unary (B.sig h) i.background) :
    B.category F h ⥤ₕ F.category i :=
  R.diagramSystem.one (B.site h) i p

lemma exists_lift_of_unaryExterior (t : CompactFraming (Inner M) w) (j : Disk.Barrel.Tangle B.port (c.read w))
    (s : UnaryExterior B c w p) (cl : i.background.Closed) :
    ∃ x : B.category F h,
      (F.disk B.port).Isomorphic ((B.forgetLift F h).obj x) (j.value F) ∧
      (R.slot B i p).obj x ∈ R.coloredValues i (.blueLink w t) := by
  obtain ⟨a, e⟩ := B.act h j.diskTangle
  refine ⟨F.objectOfTangle (B.site h) a, ?_, ?_⟩

  · have f : a.forget = unphasedDecoratedTangle _ j.diskTangle := DecoratedTangle.unphased_ext e
    have k := R.actual B a; rw [f] at k
    exact k
  · have g : CutMatches (c := fun _ => B) (fun _ : Unit => c) w (fun _ => a) :=
      fun _ => by rw [e]; rfl
    exact (R.coloredValues_blueOnly i t _).mpr
      ⟨cl, _, RealizesExterior.hit s g, (R.diagramSystem.compatible_objects (fun _ => B.site h) i p (fun _ => a)).symm⟩

lemma realizesSlot (t : CompactFraming (Inner M) w) (j : Disk.Barrel.Tangle B.port (c.read w))
    (s : UnaryExterior B c w p) (cl : i.background.Closed)
    {m : ColoredLink (Inner M)} {u : DecoratedFrame M.inside.orientation} {b : Coloring Empty}
    (post : Presentation m u 0)
    (mirror : u.Mirror (singleSlot w c B.port (markedMatching b)))
    (f : b.Fits B.port) (d : Degree) :
    ∃ v y : B.category F h,
      R.diskRules.Pure B.port b ((B.forgetLift F h).obj y) d ∧
      (R.slot B i p).obj v ∈ R.coloredValues i m ∧
      Nonempty ((B.category F h).ShiftedIso v y d) := by
  have hit : (markedMatching b).Fits B.port := ⟨inferInstanceAs (Finite Empty), f⟩
  let label := R.label h B _ hit
  let k := (F.shift (B.site h)).iso d label.obj
  refine ⟨label.obj, _, ?_, ?_, ⟨k⟩⟩
  · exact ((R.realizes_dotted_label h B _ hit).grow ⟨k.map _, fun e => e.elim⟩).cast (add_zero _)

  · obtain ⟨l, r⟩ := R.posts i post
    rw [r.eq, R.mirror i mirror l (legal_singleSlot t j.boundaryGerm hit)]
    let z := R.readout i (c := fun _ => B) p (fun _ => label)
    have : IsEmpty ((_ : Unit) × (markedMatching b).marks) := ⟨fun u => u.2.elim⟩
    exact ⟨cl, p, s, Reduction.triv z⟩

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.coloredValues

namespace DotEvaluation

variable {F : Skein.TangleOperad} (R : DotEvaluation F)
variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
  {j : Skein.TangleOperad.Color h N}

def Across (H : DisjointPlacement M.inside N.inside) (B : F.category i ⥤ₕ F.category j) : Prop :=
  ∀ ⦃m x⦄, x ∈ R.coloredValues i m → B.obj x ∈ R.coloredValues j (H.extend m)

lemma coloredValues_place
    {J : Type} [Fintype J] {L : J → Manifold.Collars.CollaredPiece 2}
    (b : ∀ t, Skein.TangleOperad.Color h (L t)) (j : Skein.TangleOperad.Color h N)
      (p : Insertion (fun t => (b t).background) j.background)
    (g : p.SupportedOnImages) (cl : j.background.Closed) {m x}
    (t : ∀ k, x k ∈ R.coloredValues (b k) (m k)) :
    F.insertion b j p x ∈ R.coloredValues j (ColoredLink.pack p.placements p.disjoint_ranges m) :=
  R.coloredValues_manifest j b p g cl (placedPair_pack ..) t

private def pair (M N : Manifold.Collars.CollaredPiece 2) :
    Bool → Manifold.Collars.CollaredPiece 2 := both M N

variable (g : FramedDiagrams)
include g

lemma across (H : DisjointPlacement M.inside N.inside) {m : ColoredLink (Inner M)}
    (l : i.background.RealizedClosedWeight m.charge) (r : j.background.RealizedClosedWeight
        (H.extend m).charge) :
    ∃ B : F.category i ⥤ₕ F.category j, R.Across H B := by
  obtain ⟨K, e, d, s, es⟩ := H.split
  obtain ⟨k, u⟩ := g.live_exists h K s.charge
  obtain ⟨y, hy⟩ := (R.coloredValues_ne k).mpr u
  let b : ∀ t, Skein.TangleOperad.Color h (pair M K t) := both i k
  let f : ∀ t, Manifold.Collars.OrientedEmbedding (pair M K t).inside N.inside := both H.f e
  let w : ∀ t, Charge (pair M K t).inside := both m.charge s.charge
  have apart : ColoredLink.DisjointRanges f := by
    rintro (_|_) (_|_) ne
    · contradiction
    · exact d
    · exact d.symm
    · contradiction
  have wt : (H.extend m).charge = ∑ t, pushCharge (f t) (w t) := by
    rw [H.wt, es, ColoredLink.charge_place, Fintype.sum_bool, add_comm]
    rfl
  obtain ⟨p, hp, t⟩ := g.blank_exists b j f apart w (both l u) (wt ▸ r)
  refine ⟨(R.diagramSystem.two b j p).left y, fun n x hx => ?_⟩
  have h := R.coloredValues_place b j p t r.closed
    (m := both n s) (x := both x y) (both hx hy)
  have eq : ColoredLink.pack p.placements p.disjoint_ranges (both n s) = H.extend n := by
    rw [ColoredLink.pack, ColoredLink.many_bool, DisjointPlacement.extend]
    apply ColoredLink.ext <;> simp only [ColoredLink.union, hp, es] <;> rfl
  rw [eq] at h
  exact h

variable {m n : ColoredLink (Inner M)}

lemma match_colors (H : DisjointPlacement M.inside N.inside)
    {x y} (l : x ∈ R.coloredValues i m) (r : y ∈ R.coloredValues j (H.extend m)) :
    ∃ B : F.category i ⥤ₕ F.category j, R.Across H B ∧ (F.category j).Isomorphic (B.obj x) y := by
  have li := (R.coloredValues_ne i).mp ⟨_, l⟩
  have rj := (R.coloredValues_ne j).mp ⟨_, r⟩
  obtain ⟨A, g⟩ := R.across g H li rj
  obtain ⟨p, v, k⟩ := R.coloredValues_unique j (g l) r
  exact ⟨A.comp (R.diagramSystem.one j j p),
    fun _ _ t => R.coloredValues_same j rj.closed v (g t), k⟩

lemma fetch (H : DisjointPlacement M.inside N.inside)
    {y} (r : y ∈ R.coloredValues j (H.extend m)) :
    ∃ (i : Skein.TangleOperad.Color h M) (B : F.category i ⥤ₕ F.category j),
      R.Across H B ∧ ∃ x ∈ R.coloredValues i m, (F.category j).Isomorphic (B.obj x) y :=
  let ⟨i, l⟩ := g.live_exists h M m.charge
  let ⟨x, k⟩ := (R.coloredValues_ne i).mpr l
  let ⟨B, t, f⟩ := R.match_colors g H k r
  ⟨_, B, t, x, k, f⟩

omit g

structure ChargeShift (M : Manifold.Collars.CollaredPiece 2) (m n : ColoredLink (Inner M))
    (d : Degree) :
    Prop where
  shiftCorrespondence : ∀ {h} (i : Skein.TangleOperad.Color h M), ShiftCorrespondence i (R.coloredValues i m) (R.coloredValues i n) d

lemma band_shiftByMoves {d} (p : GradedRelation M.inside.orientation m n d) :
    R.ChargeShift M m n d := ⟨fun i => R.shiftByMoves i p⟩

namespace ChargeShift
variable {R} {d : Degree}

lemma symm (p : R.ChargeShift M m n d) : R.ChargeShift M n m (-d) :=
  ⟨fun i => (p.shiftCorrespondence i).symm⟩

lemma trans {r e} (p : R.ChargeShift M m n d) (q : R.ChargeShift M n r e) :
    R.ChargeShift M m r (d+e) :=
  ⟨fun i => (p.shiftCorrespondence i).trans (q.shiftCorrespondence i)⟩

lemma right (p : R.ChargeShift M m n d) {x} (a : x ∈ R.coloredValues i m) :
    ∃ y ∈ R.coloredValues i n, Nonempty ((F.category i).ShiftedIso y x d) :=
  let z := adjust ((F.shift i).iso (-d) x).symm (neg_neg _)
  ⟨_, (p.shiftCorrespondence i z).mp a, ⟨z⟩⟩

lemma left (p : R.ChargeShift M m n d) {y} (a : y ∈ R.coloredValues i n) :
    ∃ x ∈ R.coloredValues i m, Nonempty ((F.category i).ShiftedIso y x d) :=
  let z := (F.shift i).iso d y
  ⟨_, (p.shiftCorrespondence i z).mpr a, ⟨z⟩⟩

include g

private lemma forward (p : R.ChargeShift M m n d) (H : DisjointPlacement M.inside N.inside)
    {x y} (c : (F.category j).ShiftedIso y x d) (a : x ∈ R.coloredValues j (H.extend m)) :
    y ∈ R.coloredValues j (H.extend n) := by
  obtain ⟨_, B, t, _, v, l⟩ := R.fetch g H a
  obtain ⟨_, b, ⟨e⟩⟩ := p.right v
  have q := adjust ((e.map B).trans l.some.change) (zero_add _)
  exact R.coloredValues_like j (t b) ⟨q.symm.compare c.symm⟩

lemma wear (p : R.ChargeShift M m n d) (H : DisjointPlacement M.inside N.inside) :
    R.ChargeShift N (H.extend m) (H.extend n) d :=
  ⟨fun _ _ _ c => ⟨p.forward g H c, p.symm.forward g H c.symm⟩⟩

end ChargeShift
end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere
