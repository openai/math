import OAI.Geometry.ExoticSphere.SectorGrading

/-!
Evaluating a labeled ball and gluing along its boundary shift the quantum degree by the Euler
contribution of the exposed surface.
-/

/-! ## A pathway in the unlifted ordinary presentation -/

namespace OAI.Geometry.Skein.Tube.Filling

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut CoreLoop BallSplitting
open ExoticSphere.ParallelCore Sector
open DiskReading Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport CoreLoop.ClosedEvaluation

noncomputable section

open Sector.Meridian Sector.Meridian.Arc Sector.Meridian.Transport
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {D : PhasedBoundaryLink R} {J : Band} {w : closedRegion T R ⊆ S.gap J.lo J.hi} {U : Arc}
variable {B : Set S.X} (F : Region.Filling (U.complement.phasedSector T h D D))
  (G : Region.Filling (U.phasedSector T h D D))

abbrev TubeDiagram (T : FramedTube S.X) (R : ℝ) (h : R < 1) := Region.Filling (tubeRegion T R h)

abbrev TubeModule (T : FramedTube S.X) (R : ℝ) (h : R < 1) := SkeinModule (tubeRegion T R h)

abbrev sew (a : Arc) (P : PhasedBoundaryLink R) :=
  (a.completes_complement.phasedGluing T h P P).sewUnphased

private lemma carrier_subset_free (P : Region S) :
    P.carrier ⊆ (ClosedEvaluation.fullSlice S).piece.freeRegion :=
  ClosedEvaluation.full_free.symm ▸ subset_univ _

private lemma whole_nil (S : Ambient) : TrivialBoundary (ClosedEvaluation.fullSlice S).piece :=
  ⟨fun _ i => (i.2 (ClosedEvaluation.full_free.symm ▸ mem_univ _)).elim,
      fun _ i => (i.2 (ClosedEvaluation.full_free.symm ▸ mem_univ _)).elim⟩

private abbrev exterior (T : FramedTube S.X) (R : ℝ) (h : R < 1) :=
  ((ClosedEvaluation.fullSlice S).piece.complement (tubeRegion T R h))

private theorem gluing (T : FramedTube S.X) (R : ℝ) (h : R < 1) :
    Region.Gluing (tubeRegion T R h) (Filling.exterior T R h)
      (ClosedEvaluation.fullSlice S).piece :=
  gluing_with_complement TrivialBoundary.idle (whole_nil _) (carrier_subset_free _)

abbrev extendByEmpty (F : TubeDiagram T R h) :=
  (gluing T R h).glueFilling F (TrivialBoundary.empty (P :=
        Filling.exterior T R h) .idle).underlying

lemma extendByEmpty_slots (F : TubeDiagram T R h) : (extendByEmpty F).slots = F.slots := by
  change F.slots++[] = _; simp

lemma extendByEmpty_on (F : TubeDiagram T R h) {x : S.X} (i : x ∈ closedRegion T R) :
    (extendByEmpty F).frame=ᶠ[𝓝 x] F.frame :=
  (gluing T R h).glueFilling_left _ _ x i

lemma extendByEmpty_off (F : TubeDiagram T R h) {x : S.X} (i : x ∉ openRegion T R) :
    (extendByEmpty F).frame=ᶠ[𝓝 x] 0 :=
   (gluing T R h).glueFilling_right _ _ x ⟨ClosedEvaluation.full_carrier.symm ▸ mem_univ x, i⟩

include w in
lemma support_weld (W : Set S.X) (u : Localization.LocalizedIn F W)
    (v : Localization.LocalizedIn G W) :
    let a := extendByEmpty ((U.completes_complement.phasedGluing T h D D).glueFilling F G)
    SeparatingCut.bodies a.slots ⊆ W ∧ EqOn a.frame (ClosedEvaluation.background
        (h := h) D J w).frame Wᶜ := by
  intro E; let L := U.completes_complement.phasedGluing T h D D; refine ⟨?_, fun x t => ?_⟩
  · dsimp only [E]; rw [extendByEmpty_slots, Gluing.glueFilling_slots, bodies_append]; exact union_subset u.balls_subset v.balls_subset
  by_cases k : x ∈ closedRegion T R; swap
  · exact (extendByEmpty_off _ (mt (@openRegion_subset S T R x) k)).self_of_nhds.trans
      (ClosedEvaluation.extendToAmbient_off J w _ x k).symm
  dsimp only [E]; rw [(extendByEmpty_on _ k).self_of_nhds, ClosedEvaluation.background, ClosedEvaluation.extendToAmbient_agrees J w _ x k]
  rcases (L.cover ▸ k : x∈ (U.complement.phasedSector T h D D).carrier ∪(U.phasedSector T h D D).carrier) with j|j
  exacts [((L.glueFilling_left F G x j).self_of_nhds).trans (u.agrees_off ⟨j, t⟩), ((L.glueFilling_right F G x j).self_of_nhds).trans (v.agrees_off ⟨j, t⟩)]

structure SectorMoves (F : Region.Filling (U.complement.phasedSector T h D D))
    (G : Region.Filling (U.phasedSector T h D D)) (b : PairEnclosure (T := T)
      (h := h) D U J w B) where
 left : PositiveDiffeomorph S
 left_isotopicIn : left.IsotopicIn (U.complement.openSector T R)
 right : PositiveDiffeomorph S
 right_isotopicIn : right.IsotopicIn (U.openSector T R)
 simpleL : Localization.LocalizedIn (F.push left left_isotopicIn.within) B
 simpleR : Localization.LocalizedIn (G.push right right_isotopicIn.within) B

variable (b : PairEnclosure (T := T) (h := h) D U J w B)

lemma exists_sectorMoves : Nonempty (SectorMoves F G b) := by
  obtain ⟨a, y, p, q, r⟩ := b.contains_segments.lower; obtain ⟨l, s, j, f, v⟩ := b.contains_segments.upper
  obtain ⟨g, t, u⟩ := Localization.exists_localized_in_interval F j f; obtain ⟨k, w, d⟩ := Localization.exists_localized_in_interval G p q
  exact ⟨⟨g, t, k, w, u.mono _ v, d.mono _ r⟩⟩

namespace SectorMoves
variable (t : SectorMoves F G b)

abbrev movedLeft := F.push t.left t.left_isotopicIn.within

abbrev movedRight := G.push t.right t.right_isotopicIn.within

abbrev closure :=
  extendByEmpty ((U.completes_complement.phasedGluing T h D D).glueFilling (t.movedLeft F G b)
      (t.movedRight F G b))

abbrev movedClosure := (t.closure F G b).push b.motion b.isotopic.within

abbrev diagram := b.toEnclosure.cuts_diagram (t.closure F G b) b.contains_segments.compact
    (support_weld (w := w) _ _ _ t.simpleL t.simpleR).1 (support_weld (w := w) _ _ _ t.simpleL
        t.simpleR).2

abbrev value := (t.diagram F G b).innerFilling.list.evaluation

end SectorMoves

def sectorEvaluation := SectorMoves.value F G b (Classical.choice (exists_sectorMoves F G b))

open EulerShift Sector.Meridian.Transport.Bidegree Retiming

local instance (M : Ambient) : TopologicalSpace.MetrizableSpace M.X := Manifold.metrizableSpace (𝓡 4) M.X

lemma degree_weld :
    bidegree ((U.completes_complement.phasedGluing T h D D).glueFilling F G) =
      bidegree F+bidegree G := by

  let P := AxisChart.standard.tilt (AxisChart.positiveAxis T)
  have v := Topology.AlexanderSpanier.hasEuler_union (patch_bound F) (patch_bound G)
    (show Topology.AlexanderSpanier.HasEuler (puncturedSheet F) (Topology.AlexanderSpanier.χ (puncturedSheet F)) from ⟨degree_eq P (AxisChart.preservesOrientation_positiveAxis T) (Gauge.replay T h U.complement D F), rfl⟩)
    (show Topology.AlexanderSpanier.HasEuler (puncturedSheet G) (Topology.AlexanderSpanier.χ (puncturedSheet G)) from ⟨degree_eq P (AxisChart.preservesOrientation_positiveAxis T) (Gauge.replay T h U D G), rfl⟩) (SlabInsertion.euler_intersection_zero T h D U F G)
  unfold bidegree; rw [SlabInsertion.puncturedSheet_union, v.2, Gluing.glueFilling_slots, List.map_append, List.sum_append, sub_zero]
  rw [show ((0, -(Topology.AlexanderSpanier.χ (puncturedSheet F)+Topology.AlexanderSpanier.χ (puncturedSheet G))) : Skein.Bidegree) = (0, -Topology.AlexanderSpanier.χ (puncturedSheet F))+(0, -Topology.AlexanderSpanier.χ (puncturedSheet G)) from Prod.ext rfl (by simp [add_comm])]; abel

lemma degree_extendByEmpty (F : TubeDiagram T R h) : bidegree (extendByEmpty F) = bidegree F := by
  unfold bidegree; rw [extendByEmpty_slots, extendByEmpty, SlabInsertion.puncturedSheet_union, show puncturedSheet (TrivialBoundary.empty (P := Filling.exterior T R h) .idle).underlying=∅ from empty_inter _, union_empty]

variable (e : HasEulerShift S.ballData)

lemma representative_degree (A : Region.Slab S) (x : Region.Filling A.piece) :
    (eulerGrading e).deg (A.representative x) = bidegree x := by
  rw [GradingRule.deg]
  change (eulerGrading e).scale _+_ = _
  rw [show (eulerGrading e).scale = AddMonoidHom.id _ from AddMonoidHom.ext fun j => Prod.ext rfl
      (one_mul _)]
  rfl

end

end OAI.Geometry.Skein.Tube.Filling

namespace OAI.Geometry.Skein.Tube.Filling

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut CoreLoop BallSplitting
open ExoticSphere.ParallelCore Sector
open DiskReading Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport CoreLoop.ClosedEvaluation

noncomputable section

open EulerShift Retiming Sector.Meridian.Transport.Bidegree
variable {S : Ambient}
variable (e : HasEulerShift S.ballData)
local notation "ρ" => eulerGrading e

section grade
variable {M : Region S} (v : Region.Filling M) (l : PositiveDiffeomorph S)
  (t : l.SupportedIn M.freeRegion)

lemma degree_push : bidegree (v.push l t) = bidegree v := by
  have j := v.puncturedRegion_move l t
  rw [bidegree, bidegree, push_slots, List.map_map]
  congr 2
  rw [puncturedSheet, j, show (v.push l t).sheet.support =
      _ from FramedSubmanifold.pushforward_diff_support v.sheet l.f,
     ← image_inter (show Injective l.f from l.f.injective)]
  exact congrArg Neg.neg (Topology.AlexanderSpanier.Complex.euler_equiv
      (Topology.AlexanderSpanier.homeomorphEquiv (l.f.toHomeomorph.isEmbedding.homeomorphImage
          (puncturedSheet v)))).symm

end grade

open BallSplitting.Substitution BallSplitting.Substitution.BallExterior DiskReading.IndexedFilling

section barter
variable (A : Region.Slab S) (p : Region.Filling A.piece)
    {u : List (SeparatingCut.Slot S)} {f : EmbeddedBall S.orientation} {K : FramedLink}
    (g : BallCut p [] u f K)

private abbrev refilling := g.exterior.insertFilling g.innerFilling

private lemma reattach : p.Reparametrization (refilling A p g) := by

  constructor
  · change List.Forall₂ _ _ ((fillingPlug g.innerFilling f).children ++ [])
    rw [g.slots_eq]
    apply List.rel_append _ (List.forall₂_refl _)
    have old (i : Fin u.length) : (u.get i).Reparam ((fillingPlug g.innerFilling f).child i) := by
      refine SeparatingCut.Slot.reparam_of_same _ _ ?_
      intro x hx
      filter_upwards [((((fillingPlug g.innerFilling f).child i).port.chart).open_source).mem_nhds
          ((((fillingPlug g.innerFilling f).child i).port).disk_subset_source hx)] with w a
      exact (f.chart.apply_symm_apply (show (u.get i).port.chart w ∈ _ from a.1.2)).symm
    have w :=
      (show ∀ {n} (f h : Fin n→SeparatingCut.Slot S), (∀ i, (f i).Reparam (h i)) →
          List.Forall₂ SeparatingCut.Slot.Reparam (List.ofFn f) (List.ofFn h) from fun {_} f h
          t => List.forall₂_iff_get.mpr
          ⟨by simp, fun i e a => by simpa using t ⟨i, by simpa using e⟩⟩) u.get
        ((fillingPlug g.innerFilling f).child) old
    rwa [List.ofFn_get] at w
  intro x hx
  by_cases h : x ∈ f.inside; swap
  · exact (g.exterior.insertFilling_outside _ h).self_of_nhds.symm
  dsimp only [refilling]
  rw [(g.exterior.insertFilling_inside g.innerFilling (f.inside_sub h)).self_of_nhds]
  obtain ⟨y, i, rfl⟩ := h; have w := f.disk_subset_source (Metric.ball_subset_closedBall i)
  ext v : 1; obtain ⟨v, rfl⟩ := (f.chart.tangentIso w).surjective v
  change p.frame (f.chart y) _ = (g.innerSheet.pushforward f.chart).frame (f.chart y) _
  erw [g.innerSheet.pushforward_frame_apply f.chart w]
  exact (DFunLike.congr_fun ((SheetGluing.inside _ _ _ g.pull_matches_cone
          (Metric.ball_subset_closedBall i)).self_of_nhds.trans
        (p.sheet.pushforward_frame f.chart.symm w)) v).symm

private def evaluateBall (D : BallExterior A.piece p.sheet [] f K)
    (L : DiskReading.IndexedFilling S.ballData K) :=
  D.attachLabel L.degree (S.ballData.enclose L.ball L.deg L.labels)

private def refillData :
    (evaluateBall A p g.exterior g.innerFilling).Substitution (refilling A p g) :=
 ⟨(fillingPlug g.innerFilling f),[],[], rfl, rfl,
    fun _ i => (g.exterior.attachLabel_outside _ _ i.2).self_of_nhds.trans
      (g.exterior.insertFilling_outside _ i.2).self_of_nhds.symm,
    fun _ i => (g.exterior.insertFilling_inside g.innerFilling (f.inside_sub i)).self_of_nhds.symm⟩

include e in
lemma degree_evaluateBall : bidegree p = bidegree (evaluateBall A p g.exterior g.innerFilling) := by
  let r := reattach A p g; let L := refilling A p g
  let k := refillData A p g
  rw [←representative_degree e, ←representative_degree e]; refine Eq.trans ((ρ).deg_reparam (F := A.representative p) (G := A.representative L) ⟨r.slots, r.frame⟩) ((ρ).deg_plug ?_).symm
  exact ⟨_, _, k.substitution, k.parent_slots, k.child_slots, k.away, k.body⟩

end barter
variable {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {D : PhasedBoundaryLink R} {J : Band} {w : closedRegion T R ⊆ S.gap J.lo J.hi} {U : Arc}
variable {B : Set S.X} (F : Region.Filling (U.complement.phasedSector T h D D))
  (G : Region.Filling (U.phasedSector T h D D))
variable (b : PairEnclosure (T := T) (h := h) D U J w B)

private abbrev fillBall (j : Skein.Bidegree) (x : S.ballData.Label b.toEnclosure.link j) :=
    (b.toEnclosure.cuts_background (by rw [ClosedEvaluation.background, ClosedEvaluation.extendToAmbient_slots]; rfl)).exterior.attachLabel j x

def degreeShift := -bidegree (fillBall b 0 0)

lemma degree_fillBall {j : Skein.Bidegree} (x : S.ballData.Label b.toEnclosure.link j) :
    bidegree (fillBall b j x) = j-degreeShift b := by
  have H (j : Skein.Bidegree) (x : S.ballData.Label b.toEnclosure.link j) :
      (fillBall b j x).puncturedRegion = (fullSlice S).piece.carrier \ b.ball.inside := by
    change _ \ holes [Slot.mk b.ball b.link j x] = _
    rw [holes_cons, holes_nil, union_empty]
  have v : puncturedSheet (fillBall b j x)=puncturedSheet (fillBall b 0 0) := by rw [puncturedSheet,puncturedSheet,H,H]; rfl
  unfold degreeShift bidegree
  rw [v, show ((fillBall b j x).slots.map SeparatingCut.Slot.deg).sum = j from List.sum_singleton, show ((fillBall b 0 0).slots.map SeparatingCut.Slot.deg).sum = 0 from List.sum_singleton]; abel

namespace SectorMoves
variable (t : SectorMoves F G b)
include e
lemma diagram_degree :
    (t.diagram F G b).innerFilling.degree = degreeShift b+(bidegree F+bidegree G) := by
  let P := t.movedClosure F G b; let v := t.diagram F G b
  have i : bidegree P = bidegree F+bidegree G := by
    dsimp only [P, SectorMoves.movedClosure, SectorMoves.closure]; rw [degree_push _, degree_extendByEmpty _, degree_weld]; unfold SectorMoves.movedLeft SectorMoves.movedRight; erw [degree_push _, degree_push _]
  let A' := v.innerFilling
  let K := (fullSlice S).piece
  let a := S.ballData.enclose A'.ball A'.deg A'.labels
  let s := fillBall b A'.degree a
  let f' := evaluateBall (fullSlice S) P v.exterior A'
  have α : bidegree P = bidegree f' := degree_evaluateBall e _ P v
  have β : bidegree s = bidegree f' := by
    suffices φ : puncturedSheet s = puncturedSheet f' by
      change (s.slots.map SeparatingCut.Slot.deg).sum+(0, -Topology.AlexanderSpanier.χ (puncturedSheet s)) = _; rw [φ]; rfl
    have q :=
      (support_weld (w := w) (t.movedLeft F G b) (t.movedRight F G b) B t.simpleL t.simpleR).2
    let l := b.toEnclosure.ball
    ext x; by_cases y : x ∈ l.inside
    · exact iff_of_false (fun p => p.2.2 ((holes_cons ..).symm ▸ Or.inl y))
        (fun p => p.2.2 ((holes_cons ..).symm ▸ Or.inl y))
    have g1 : f'.frame x = P.frame x := (v.exterior.attachLabel_outside _ a y).self_of_nhds
    have g2 :
        s.frame x = ((background (T := T) (h := h) D J w).push b.motion b.isotopic.within).frame
          x :=
      BallExterior.attachLabel_outside _ _ a y |>.self_of_nhds
    have j2 : b.motion.f.symm x ∈ Bᶜ :=
      fun p => y (b.toEnclosure.image_subset_interior ⟨_, p, b.motion.f.apply_symm_apply x⟩)
    rw [Filling.push_frame] at g2
    change f'.frame x = ((t.closure F G b).push b.motion b.isotopic.within).frame x at g1
    rw [Filling.push_frame, q j2] at g1
    change (_ ∧ x ∈ s.puncturedRegion) ↔ (_ ∧ x ∈ f'.puncturedRegion)
    simp only [← FramedSubmanifold.frame_ne]; rw [show s.sheet.frame x = f'.sheet.frame x from g2.trans g1.symm]; rfl
  erw [degree_fillBall] at β
  change A'.degree = _
  rw [←i, α, ←β]; abel

end SectorMoves

end

end OAI.Geometry.Skein.Tube.Filling
