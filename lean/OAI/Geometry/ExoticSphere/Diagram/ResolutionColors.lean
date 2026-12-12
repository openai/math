import OAI.Geometry.ExoticSphere.Diagram.ReversalEvaluation

/-!
The central chart assigns compatible boundary colors to the crossing and its two resolutions.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

abbrev unmarkedThroughColoring : Coloring Empty where
  color := Bool
  west x := [x]
  east x := [x]
  mark := Empty.elim

def bar : Bool → Coloring Empty
  | false => unmarkedThroughColoring
  | true => .band

def bend : Bool → Coloring Empty
  | false => unmarkedThroughColoring
  | true => .erase .capCup

lemma bend_fits (q) : (markedMatching (bend q)).Fits (middlePort q) := by
  refine ⟨inferInstanceAs (Finite Empty), ?_⟩
  cases q
  · have e : (Coloring.through 1).Similar unmarkedThroughColoring := by
      let e : (Fin 1 → Bool) ≃ Bool :=
        ⟨fun f => f 0, fun x _ => x, fun _ => funext (by intro i; fin_cases i; rfl),
          fun _ => rfl⟩
      exact ⟨⟨e, fun _ => rfl, fun _ => rfl, fun i => i.elim⟩⟩
    exact (Coloring.Fits.through rfl rfl rfl).similar e
  exact (Coloring.capCup_fits rfl rfl rfl).erase

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
variable [T2Space M.X] {q : Bool} {s : ExteriorSupport d q} {r : ReversedPatch s} {w : Frame M}

namespace ExteriorSupport
variable (s : ExteriorSupport d q)

lemma d_jig : Disk.Barrel.Tangle (middlePort q) (d.middleChart.read s.originalFrame) :=
  d.middleChart.tangle s.d_hem (fun _ _ => (s.tidy_strandFrame true).frameRegularity _)

lemma l_jig : Disk.Barrel.Tangle longPort (d.longChart.read s.originalFrame) :=
  d.longChart.tangle s.l_hem (fun _ _ => (s.tidy_strandFrame true).frameRegularity _)

end ExteriorSupport

namespace AttachedChart
variable (d : AttachedChart o)

abbrev endPlacements (e : Bool) : MarkedChart o :=
  ⟨d.endChart e, endPort e, markedMatching (endColoring e)⟩

abbrev middlePlacement (q : Bool) (_ : Unit) : MarkedChart o :=
  ⟨d.middleChart, middlePort q, markedMatching (bend q)⟩

abbrev resolutionPlacements (q : Bool) := Sum.elim d.endPlacements (d.middlePlacement q)

abbrev markedPlacement (_ : Unit) : MarkedChart o :=
  ⟨d.markingChart, Disk.CouponChart.doubleEnds, markedMatching .capCup⟩

end AttachedChart

abbrev resolutionBoxes (i : Bool ⊕ Unit) := Sum.elim endBox (fun _ => middleBox) i

namespace FilledResolution

variable (z : FilledResolution r w)
include z

lemma legal : (decoratedFrame w (d.resolutionPlacements q)).Legal := by
  refine ⟨inferInstanceAs (Finite (Bool ⊕ Unit)), z.tidy, ⟨?_, ?_⟩, ?_⟩
  · rintro (e|_) (f|_) ne
    · exact z.evaluation.apart (ne ∘ congrArg Sum.inl)
    · exact (d.chart.sep middleBox_within_outerBox (endBox_within_outerBox e)
          (middleBox_disjoint_endBox e)).symm
    · exact d.chart.sep middleBox_within_outerBox (endBox_within_outerBox f)
        (middleBox_disjoint_endBox f)
    · exact (ne rfl).elim
  · rintro (e|_)
    · exact z.evaluation.hems e
    · exact z.d_hem
  · rintro (e|_)
    · exact endColoring_fits e
    · exact bend_fits q

lemma long :
    Disk.Barrel.Configuration endPort longPort (fun e => longBox.inset (longEndBox e))
      (d.longChart.read w) :=
  case_group z.tidy z.evaluation z.l_hem (fun e => longBox.clear _ (longEndBox_within_longBox e))
    d.l_endChart

omit [T2Space M.X] z in
lemma trio_f (d : AttachedChart o) (q) (i) :
    d.innerChart.f ∘ (innerBox.inset (resolutionBoxes i)).f = (d.resolutionPlacements q i).c.f := by
  cases i
  · exact d.chart.comp innerBox_within_outerBox (endBox_within_outerBox _)
  · exact d.chart.comp innerBox_within_outerBox middleBox_within_outerBox

lemma spread :
    Disk.Barrel.Configuration (MarkedChart.p ∘ d.resolutionPlacements q) (innerPort q)
      (innerBox.inset ∘ resolutionBoxes) (d.innerChart.read w) :=
  case_group z.tidy z.legal.fits_slot z.g_hem
    (fun
      | .inl e => innerBox.clear _ (endBox_within_innerBox e)
      | .inr _ => innerBox.clear _ middleBox_within_innerBox)
    (fun i => (trio_f d q i).eventuallyEq)

end FilledResolution

lemma ReversedPatch.markingCase (r : ReversedPatch s) :
    Disk.Barrel.Configuration (fun _ : Unit => Disk.CouponChart.doubleEnds) (innerPort q)
      (fun _ => innerBox.inset markingBox) (d.innerChart.read r.correctedFrame) :=
  case_group r.terminal.tidy r.terminal.realizesFrame r.field_hem
    (fun _ => innerBox.clear _ markingBox_within_innerBox)
    (fun _ => (d.chart.comp innerBox_within_outerBox markingBox_within_outerBox).eventuallyEq)

namespace BoxChart

omit [T2Space M.X]
variable {R B : AxialBox} {m : BoxChart o R} {i : R.Within B}

lemma clean_jig
    (h : ∀ p ∈ B.body, ∃ l, MatchesStrandsAt (m.read w) l p) :
    Flat ((m.band i).read w) ∧ PositiveVertical ((m.band i).read w) := by
  constructor
  · intro p a b
    obtain ⟨_, t⟩ := h _ ((B.place_body p).mpr a)
    exact AxialBox.planar.mp (t.flat ((m.trace_supp _ _ a).mp b))
  · intro p a b
    obtain ⟨_, t⟩ := h _ ((B.place_body p).mpr a)
    exact m.trace_vertical i w a (t.vertical ((m.trace_supp _ _ a).mp b))

variable {J : Type} {p : J → Ends} {Q : Ends} {E : J → AxialBox}

lemma mem_exterior (x) :
    x ∈ exterior (fun j => B.inset (E j)) ↔
    ∀ j, B.place x ∉ (E j).interior :=
  exterior_iff.trans (forall_congr' fun _ => not_congr (B.hole _ x))

variable (k : Disk.Barrel.Configuration p Q (fun j => B.inset (E j)) ((m.band i).read w))

lemma skin (x) :
    x ∈ k.support ↔
    B.place x ∈ B.body ∧ (∀ j, B.place x ∉ (E j).interior) ∧ B.place x ∈ TangleCategory.support (m.read w) := by
  rw [Configuration.support, Tangle.support, mem_inter_iff, mem_inter_iff, mem_exterior, and_assoc,
      B.place_body]
  exact and_congr_right fun a => and_comm.trans (and_congr Iff.rfl (m.trace_supp i w a))

lemma clean
    (h : ∀ x ∈ B.body, (∀ j, x ∉ (E j).interior) → x ∈ TangleCategory.support (m.read w) →
      x.2 = 0 ∧ 0 < m.read w x Diagram.vertical 0) :
    k.Planar ∧ k.Vertical := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j x _ e
    exact ⟨(B.inset_vertical _ x e).1, (B.inset_vertical _ x e).2⟩
  · intro x f
    obtain ⟨a, n, r⟩ := (skin k x).mp f
    exact AxialBox.planar.mp (h _ a n r).1
  · intro x f
    obtain ⟨a, n, r⟩ := (skin k x).mp f
    exact m.trace_vertical i w f.1.1 (h _ a n r).2

end BoxChart

omit [T2Space M.X] in
lemma ExteriorSupport.d_clean (s : ExteriorSupport d q) :
    Flat (d.middleChart.read s.originalFrame) ∧ PositiveVertical
      (d.middleChart.read s.originalFrame) :=
  BoxChart.clean_jig (fun _ m => ⟨_, s.type_originalFrame (middleBox_within_outerBox m)⟩)

omit [T2Space M.X] in
lemma ExteriorSupport.l_clean (s : ExteriorSupport d q) :
    Flat (d.longChart.read s.originalFrame) ∧ PositiveVertical (d.longChart.read s.originalFrame) :=
  BoxChart.clean_jig (fun _ m => ⟨_, s.longChart_originalFrame (longBox_within_outerLongBox m)⟩)

lemma FilledResolution.l_clean (z : FilledResolution r w) : z.long.Planar ∧ z.long.Vertical :=
  BoxChart.clean z.long (fun _ m n f =>
    let k := z.strands_in_longChart (longBox_within_outerLongBox m) n
    ⟨k.flat f, k.vertical f⟩)

lemma FilledResolution.g_clean (z : FilledResolution r w) : z.spread.Planar ∧ z.spread.Vertical :=
  BoxChart.clean (E := resolutionBoxes) z.spread (fun _ m n f =>
    let k := z.field (innerBox_within_outerBox m) (fun e => n (.inl e))
    ⟨k.flat f, k.vertical f⟩)

lemma ReversedPatch.s_clean (r : ReversedPatch s) : r.markingCase.Planar ∧ r.markingCase.Vertical :=
  BoxChart.clean (E := fun _ => markingBox) r.markingCase (fun _ m _ => r.proof_level
      (innerBox_within_outerBox m))

structure ResolutionLaws (s : ExteriorSupport d q) : Prop where
  exteriorSupport : EquivalentMatching (markedMatching s.d_jig.matching) (markedMatching (bar q))
  fold (r : ReversedPatch s) {w} (z : FilledResolution r w) :
    EquivalentMatching (plug z.long (fun e => markedMatching (endColoring e))) (markedMatching s.l_jig.matching)
  align (r : ReversedPatch s) {w} (z : FilledResolution r w) :
    r.ComponentsSeparate →
    EquivalentMatching (plug r.markingCase (fun _ => markedMatching .capCup))
      (plug z.spread (MarkedChart.a ∘ d.resolutionPlacements q))

lemma ResolutionLaws.first (c : ResolutionLaws s) :
    Presentation s.initial (singleSlot s.originalFrame d.middleChart (middlePort q)
        (markedMatching (bar q))) 0 :=
  (Presentation.blueDegree _ _).regrade_of_equiv
    ((ChangePresentation.flat s.d_jig s.d_clean.1 s.d_clean.2).trans_zero
        (.equivalentMatching c.exteriorSupport))

omit [T2Space M.X] in
lemma changePresentation_peak_zero {s s' t t' : DecoratedFrame o}
    (l : t.Legal) (x : ChangePresentation s s' 0) (y : ChangePresentation t t' 0)
    (h : s'.Mirror t') : ChangePresentation s t 0 := by
  simpa only [sub_self] using ChangePresentation.peak l x y h

namespace ResolutionLaws

lemma spread (c : ResolutionLaws s) (z : FilledResolution r w) (h : r.ComponentsSeparate) :
    Presentation r.correctedDiagram (decoratedFrame w (d.resolutionPlacements q)) 0 := by
  have u :
      ChangePresentation (decoratedFrame r.correctedFrame d.markedPlacement)
        (singleSlot r.correctedFrame d.innerChart (innerPort q)
          (plug r.markingCase (fun _ => markedMatching .capCup))) 0 :=
    .all ⟨_, r.markingCase, fun _  _ _ => congrFun (d.chart.comp innerBox_within_outerBox markingBox_within_outerBox) _,
      .planar r.s_clean.1 r.s_clean.2⟩
  have v :
      ChangePresentation (decoratedFrame w (d.resolutionPlacements q))
        (singleSlot w d.innerChart (innerPort q) (plug z.spread (MarkedChart.a ∘ d.resolutionPlacements q))) 0 :=
    .all ⟨_, z.spread, fun i  _ _ => congrFun (FilledResolution.trio_f d q i) _,
      .planar z.g_clean.1 z.g_clean.2⟩
  exact (Presentation.ofCompletePresentation r.terminal).regrade_of_equiv
    (changePresentation_peak_zero z.legal u v
      (mirror_singleSlot (fun _ n => (z.outside_g n).eq_of_nhds.symm)
        (c.align r z h)))

lemma close (c : ResolutionLaws s) (z : FilledResolution r w) :
    ChangePresentation (decoratedFrame w (d.resolutionPlacements q))
      (decoratedFrame s.originalFrame (d.middlePlacement q)) 0 := by
  have l : (decoratedFrame s.originalFrame (d.middlePlacement q)).Legal :=
    legal_singleSlot (s.tidy_strandFrame true) s.d_hem (bend_fits q)
  have u :
      ChangePresentation (decoratedFrame w (d.resolutionPlacements q))
        (decoratedFrame w (plusOne d.longChart longPort
          (plug z.long (fun e => markedMatching (endColoring e))) (d.middlePlacement q))) 0 :=
    .group ⟨_, z.long, fun e _ m =>
        subset_of_mem_nhdsSet (d.l_endChart e) (bore_subset m),
      .planar z.l_clean.1 z.l_clean.2⟩
      (fun _ => d.d_l.symm)

  have v :
      ChangePresentation (decoratedFrame s.originalFrame (d.middlePlacement q))
        (decoratedFrame s.originalFrame (plusOne d.longChart longPort (markedMatching s.l_jig.matching) (d.middlePlacement q))) 0 :=
    ChangePresentation.zero_trans
      (ChangePresentation.reindex (.symm (.emptySum _ _)) (fun _ => rfl))
      (.group (s := Empty.elim)
        ⟨_, empty_configuration s.l_jig, fun i => i.elim, .flat s.l_clean.1 s.l_clean.2⟩
        (fun _ => d.d_l.symm))
  refine changePresentation_peak_zero l u v ⟨⟨.refl _, ?_⟩, ?_⟩
  · rintro (_|_)
    · exact ⟨.rfl, rfl, c.fold r z⟩
    · exact ⟨.rfl, rfl, .refl _⟩
  · intro _ k
    exact (z.outside_l (exterior_iff.mp k none)).eq_of_nhds

lemma second (F : Realizability) (c : ResolutionLaws s) (h : r.ComponentsSeparate) :
    Presentation r.correctedDiagram (singleSlot s.originalFrame d.middleChart (middlePort q)
        (markedMatching (bend q))) 0 :=
  let ⟨_, z⟩ := r.bind F
  (c.spread z h).regrade_of_equiv (c.close z)

end ResolutionLaws

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

abbrev boundaryColor {I : Type} (s : Coloring I) (c : s.color) (e : Bool) :=
  if e then s.east c else s.west c

abbrev Fine {I : Type} (s : Coloring I) :=
  ∀ c c' : s.color, (∀ e, boundaryColor s c e = boundaryColor s c' e) →
    (∀ i, s.mark i c = s.mark i c') → c = c'

def endpoints (B : AxialBox) (p : Ends) (e : Bool) : List Solid :=
  List.ofFn fun i => B.place (p.endpoint e i)

structure ColoringData (J : Type) where
  support : Set Solid
  endpoints : Bool → List Solid
  localEndpoints : J → Bool → List Solid
  label : J → MarkedMatching

variable {J : Type}

namespace ColoringData
variable (s : ColoringData J)

abbrev Marks := Σ j, (s.label j).marks

abbrev LocalColors := ∀ j, (s.label j).b.color

abbrev markingColor (c : s.LocalColors) (i : s.Marks) :=
  (s.label i.1).b.mark i.2 (c i.1)

structure Color (f : Solid → Bool) (c : s.LocalColors) : Prop where
  ct : ContinuousOn f s.support
  seal_eq (j e) : (s.localEndpoints j e).map f = boundaryColor (s.label j).b (c j) e

variable {I : Type}

structure MatchesTarget (b : Coloring I) where
  markingEquiv : s.Marks ≃ I
  globalColor : b.color → Solid → Bool
  localColors : b.color → s.LocalColors
  fine : Fine b
  right (x) : s.Color (globalColor x) (localColors x)
  lips (x e) : (s.endpoints e).map (globalColor x) = boundaryColor b x e
  marks (x i) : s.markingColor (localColors x) i = b.mark (markingEquiv i) x
  surj {g c} : s.Color g c → ∃ x, EqOn (globalColor x) g s.support ∧ ∀ j, localColors x j = c j

variable {p : J → Ends} {q : Ends}
variable {B : AxialBox} {E : J → AxialBox} {w : BarrelFrame}

structure Depicts (k : Disk.Barrel.Configuration p q (B.inset ∘ E) w) : Prop where
  support (x) : x ∈ k.support ↔ B.place x ∈ s.support
  endpoints (e) : s.endpoints e = LocalCrossings.endpoints B q e
  localEndpoints (j e) : s.localEndpoints j e = LocalCrossings.endpoints (E j) (p j) e

variable {s} {k : Disk.Barrel.Configuration p q (B.inset ∘ E) w} (h : s.Depicts k)

lemma same {b : Coloring I} (a : s.MatchesTarget b) (h : s.Depicts k) :
    (plug k s.label).Same (markedMatching b) := by
  have ct (x) : ContinuousOn ((a.globalColor x) ∘ B.place) k.support :=
    (a.right x).ct.comp (fun _ _ => (B.smoothAt _).continuous.continuousWithinAt)
      (fun _ m => (h.support _).mp m)

  let c := plug k s.label
  have stamp (x j e) :
      boundaryColor (s.label j).b (a.localColors x j) e = List.ofFn fun i =>
        (LocallyConstantColor.make (ct x)).color ((B.inset (E j)).f ((p j).endpoint e i)) := by
    rw [← (a.right x).seal_eq, h.localEndpoints, LocalCrossings.endpoints, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    refine Eq.trans ?_ (LocallyConstantColor.make_eq (ct x) (k.marked_mem j e i)).symm
    exact congrArg (a.globalColor x) (B.erase ..).symm
  let F (x) : c.b.color :=
    ⟨LocallyConstantColor.make (ct x), a.localColors x, fun j => stamp x j false, fun j => stamp x j true⟩
  have lips (x e) : boundaryColor c.b (F x) e = boundaryColor b x e := by
    rw [← a.lips, h.endpoints, LocalCrossings.endpoints, List.map_ofFn]
    rw [show boundaryColor c.b (F x) e = List.ofFn fun i =>
      (LocallyConstantColor.make (ct x)).color (q.endpoint e i) by cases e <;> rfl]
    exact congrArg List.ofFn (funext fun i => LocallyConstantColor.make_eq (ct x)
        (k.endpoint_support e i))
  have marks (x i) : c.b.mark i (F x) = b.mark (a.markingEquiv i) x := a.marks x i
  have inj : Injective F :=
    fun x y e => a.fine x y
      (fun e' => by rw [← lips, ← lips, e])
      (a.markingEquiv.surjective.forall.mpr fun i => by rw [← marks, ← marks, e])

  have surj : Surjective F := by
    intro y
    change k.Coloring (fun j => (s.label j).b) at y
    have good : s.Color (y.color ∘ B.toLocal) y.colors := by
      constructor
      · exact y.continuousOn.comp
          (fun _ _ => (LocalDiffeoAt.continuous (B.pos_toLocal.regular _)).continuousWithinAt)
          (fun _ m => (h.support _).mpr ((B.pu _).symm ▸ m))
      intro j e
      have R : boundaryColor (s.label j).b (y.colors j) e = List.ofFn fun i =>
          y.color ((B.inset (E j)).f ((p j).endpoint e i)) := by
        cases e
        · exact y.west j
        exact y.east j
      rw [h.localEndpoints, LocalCrossings.endpoints, List.map_ofFn, R]
      refine congrArg List.ofFn (funext fun i => ?_)
      rw [comp_apply, comp_apply, ← B.erase, B.up]
    obtain ⟨x, g, sp⟩ := a.surj good
    refine ⟨x, Configuration.Coloring.ext (fun z m => (LocallyConstantColor.make_eq (ct x) m).trans
          ?_) sp⟩
    rw [comp_apply, g ((h.support z).mp m), comp_apply, B.up]
  exact ⟨a.markingEquiv, .symm ⟨⟨Equiv.ofBijective F ⟨inj, surj⟩,
    fun x => lips x false, fun x => lips x true, fun i x => marks x i⟩⟩⟩

end ColoringData

abbrev strandsAtX (l : List StrandType) (x : ℝ) := l.map (fun j => j.atX x)

def AxialBox.axialPointX (B : AxialBox) (e : Bool) :=
  B.axialCenter + B.halfLength * (if e then 1 else -1)

lemma OrderedStrands.endpoints_eq {B : AxialBox} {l} (h : OrderedStrands B l) {E : AxialBox}
    (yr : B.lateralCenter = E.lateralCenter) (rr : B.radius = E.radius)
    (p : Ends) (e : Bool) (r : p.side e = h.mouth) :
    strandsAtX l (E.axialPointX e) = LocalCrossings.endpoints E p e := by
  rw [LocalCrossings.endpoints]
  unfold Ends.endpoint
  rw [r]
  conv_lhs =>
    unfold strandsAtX
    arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Boundary.endpoint, h.ordinate_eq_offset, AxialBox.offset, yr, rr]
  exact (E.place_offset ..).symm

lemma OrderedStrands.seals {B : AxialBox} {l} (h : OrderedStrands B l) (e) :
    strandsAtX l (B.axialPointX e) = LocalCrossings.endpoints B (.through h.mouth) e :=
  h.endpoints_eq rfl rfl _ e (by cases e <;> rfl)

abbrev wide (e s : Bool) := s == e

lemma lowerStrands_endpoints (e s : Bool) {B : AxialBox}
    (yr : (endBox e).lateralCenter = B.lateralCenter) (rr : (endBox e).radius = B.radius) :
    strandsAtX (lowerStrands (wide e s)) (B.axialPointX s) = LocalCrossings.endpoints B
      (endPort e) s :=
  (end_ordered e _).endpoints_eq yr rr _ _ (by cases e <;> cases s <;> rfl)

abbrev chooseColor (a : Bool × Bool) (p : Solid) :=
  if p.1.2 < -(13/25) then a.2 else a.1

lemma chooseColor_low (a u x) : chooseColor a ((low u).atX x) = a.1 :=
  ite_eq_right (by norm_num [atX, point, y])

lemma chooseColor_doublet (a b x) : chooseColor a ((doublet b).atX x) = a.2 :=
  ite_eq_left (by cases b <;> norm_num [atX, point, y])

lemma chooseColor_top (a x) : chooseColor a (topbar.atX x) = a.1 :=
  ite_eq_right (by norm_num [atX, point, y])

lemma chooseColor_ct (a) (j : StrandType) {p} (h : j.On p) :
    ContinuousAt (chooseColor a) p := by
  have ne : p.1.2 ≠ -(13/25) := by
    rw [((j.on_iff p).mp h).1]
    cases j
    case doublet b => cases b <;> norm_num [y]
    all_goals norm_num [y]
  have ct := (show Continuous (fun p : Solid => p.1.2) by fun_prop).continuousAt (x := p)
  rcases ne.lt_or_gt with l|l
  · exact (continuousAt_const (y := a.2)).congr
      ((ct.eventually (eventually_lt_nhds l)).mono fun _ m => (ite_eq_left m).symm)
  · exact (continuousAt_const (y := a.1)).congr
      ((ct.eventually (eventually_gt_nhds l)).mono fun _ m => (ite_eq_right m.not_gt).symm)

abbrev readX (f : Solid → Bool) (l) (x) :=
  (strandsAtX l x).map f

lemma chooseColor_lowerStrands (a w x) :
    readX (chooseColor a) (lowerStrands w) x = edges w a.1 a.2 := by
  cases w <;> simp [readX, strandsAtX, lowerStrands, resolutionLaws, twins, lanes, topLane, edges, chooseColor_low, chooseColor_doublet]

lemma readX_congr {f g : Solid → Bool} {l : List StrandType} {x y} :
    readX f l x = readX g l y ↔ ∀ j ∈ l, f (j.atX x) = g (j.atX y) := by
  simp [readX, strandsAtX, List.map_inj_left]

lemma readX_same {f : Solid → Bool} {l : List StrandType} {raw}
    (ct : ContinuousOn f raw) {s : Set ℝ} (pr : IsPreconnected s)
    (inc : ∀ j ∈ l, MapsTo j.atX s raw) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    readX f l x = readX f l y :=
  readX_congr.mpr fun j m => pr.constant (ct.comp j.ct.continuousOn (inc j m)) hx hy

lemma boundaryColor_endColoring (e : Bool) (a : Bool × Bool) (s : Bool) :
    boundaryColor (endColoring e) a s = edges (wide e s) a.1 a.2 := by cases e <;> cases s <;> rfl

lemma wide_right (e) : wide e e = true := by cases e <;> rfl

lemma wide_left (e) : wide e (!e) = false := by cases e <;> rfl

lemma lowerStrands_short {w j} (k : j ∈ lowerStrands w) : |j.y - -(1/2)| < 3/50 :=
  j.not_topbar (by rintro rfl; cases w <;> simp [lowerStrands, resolutionLaws, twins, lanes, topLane] at k)

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

def intervalX (e : Bool) (x : ℝ) := if e then x else -x

def east (x : ℝ) : Bool := decide (0 < x)

lemma side_iff (e p) : side e p ↔ 0 < intervalX e (axisCoord p) := by
  cases e <;> simp [side, intervalX]

lemma intervalX_east (x) : intervalX (east x) x = |x| := by
  by_cases h : 0 < x
  · simp [east, h, intervalX, abs_of_pos h]
  simp [east, h, intervalX, abs_of_nonpos (not_lt.mp h)]

lemma east_of {e x} (h : 0 < intervalX e x) : east x = e := by
  cases e
  · exact decide_eq_false (neg_pos.mp h).not_gt
  exact decide_eq_true h

lemma east_germ {p} (h : axisCoord p ≠ 0) :
    ∀ᶠ t in 𝓝 p, east (axisCoord t) = east (axisCoord p) := by
  have pos : 0 < intervalX (east (axisCoord p)) (axisCoord p) := by rw [intervalX_east]; exact abs_pos.mpr h
  have ct : Continuous (intervalX (east (axisCoord p)) ∘ axisCoord) := by
    cases east (axisCoord p)
    · exact continuous_axisCoord.neg
    exact continuous_axisCoord
  exact (ct.continuousAt.eventually (eventually_gt_nhds pos)).mono fun _ m => east_of m

abbrev axialInterval (e) (a b : ℝ) := (intervalX e) ⁻¹' Icc a b

lemma intervalX_pr (e a b) : IsPreconnected (axialInterval e a b) := by
  cases e
  · have : axialInterval false a b = Icc (-b) (-a) :=
      Set.ext fun x => by
        change a ≤ -x ∧ -x ≤ b ↔ -b ≤ x ∧ x ≤ -a
        constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [this]; exact isPreconnected_Icc
  exact isPreconnected_Icc

lemma intervalX_interval {e a b x} (h : 0 < a) (m : x ∈ axialInterval e a b) :
    east x = e ∧ |x| ∈ Icc a b :=
  let k := east_of (h.trans_le m.1)
  ⟨k, by rw [← intervalX_east, k]; exact m⟩

lemma g_axialPoint (e) : intervalX e (innerBox.axialPointX e) = 4/5 := by
  cases e <;> norm_num [intervalX, innerBox, AxialBox.axialPointX]

namespace ResolutionColors

abbrev Base (q : Bool) := (bend q).color

abbrev chooseSide (a : Bool × Bool) (e : Bool) := if e then a.2 else a.1

def base : {q : Bool} → ResolutionColors.Base q → Bool → Bool
  | false,x,_ => x
  | true,x,e => chooseSide x e

abbrev ColorPair (q : Bool) := ResolutionColors.Base q × (Bool × Bool)

variable {q : Bool}

def colorPair (a : ColorPair q) (e : Bool) : Bool × Bool := (base a.1 e, chooseSide a.2 e)

abbrev resolutionColoring (q : Bool) : Coloring Unit where
  color := ColorPair q
  west a := (Coloring.capCup.west a.2) ++ (bend q).west a.1
  east a := (Coloring.capCup.east a.2) ++ (bend q).east a.1
  mark _ a := a.2.1

lemma fine (q) : Fine (resolutionColoring q) := by
  intro a b l _
  have u := l false
  have v := l true
  have tv : a.2 = b.2 := Prod.ext (List.cons.inj u).1 (List.cons.inj v).1
  have w : (bend q).west a.1 = (bend q).west b.1 := (List.cons.inj (List.cons.inj u).2).2
  have e : (bend q).east a.1 = (bend q).east b.1 := (List.cons.inj (List.cons.inj v).2).2
  refine Prod.ext ?_ tv
  cases q
  · exact (List.cons.inj w).1
  exact Coloring.capCup_injectiveBoundary w e

abbrev colorAt (a : ColorPair q) (p) := chooseColor (colorPair a (east (axisCoord p))) p

lemma ct (a : ColorPair q) {p} (j : StrandType) (h : j.On p) (k : axisCoord p ≠ 0) :
    ContinuousAt (colorAt a) p :=
  (chooseColor_ct (colorPair a (east (axisCoord p))) j h).congr
    ((east_germ k).mono fun z e => by rw [colorAt, e])

variable (a : ColorPair q) {x : ℝ} {e : Bool}

lemma read (ex : east x = e) (l) :
    readX (colorAt a) l x = readX (chooseColor (colorPair a e)) l x := by
  rw [← ex]; exact readX_congr.mpr (fun _ _ => rfl)

lemma lowerStrands_read (ex : east x = e) (w) :
    readX (colorAt a) (lowerStrands w) x = edges w (base a.1 e) (chooseSide a.2 e) :=
  (read a ex _).trans (chooseColor_lowerStrands ..)

lemma twins_read (ex : east x = e) :
    readX (colorAt a) twins x = boundaryColor .capCup a.2 e := by
  rw [read a ex]
  simp [readX, strandsAtX, twins, chooseColor_doublet]
  cases e <;> rfl

lemma lanes_read (ex : east x = e) (u) :
    readX (colorAt a) (lanes q u) x = boundaryColor (bend q) a.1 e := by
  rw [read a ex]
  cases q <;> simp [readX, strandsAtX, lanes, topLane, chooseColor_low, chooseColor_top] <;> cases e <;> rfl

lemma col_read (ex : east x = e) :
    readX (colorAt a) (resolutionLaws q) x = boundaryColor (resolutionColoring q) a e := by
  rw [show boundaryColor (resolutionColoring q) a e = boundaryColor .capCup a.2 e ++ boundaryColor (bend q) a.1 e by cases e <;> rfl,
    ← twins_read a ex, ← lanes_read a ex false]
  simp only [readX, strandsAtX, resolutionLaws, List.map_append]

lemma lips (e) :
    readX (colorAt a) (resolutionLaws q) (innerBox.axialPointX e) = boundaryColor
      (resolutionColoring q) a e :=
  col_read a (east_of (by rw [g_axialPoint]; norm_num))

end ResolutionColors

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
