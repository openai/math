import OAI.Geometry.Skein.BoundaryAction
import OAI.Geometry.Skein.CylinderMovie.FrameEnds

/-!
Collar insertion preserves admissibility and gives the evaluation on boundary fillings.
-/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

def AdmissibleDepth (q : PhasedFilling K W x) (d : OpenUnit) :=
  ∃ e : OpenUnit, d < e ∧ ∀ t : W.bd.X × OpenUnit, t.2 < e →
    (∀ i ∈ q.diagram.list, W.body.innerCollar t ∉ i.body) ∧
    pullFrame (W.bd.prod openUnitInterval) W.body.innerCollar q.diagram.w t =
      pullFrame (W.bd.prod openUnitInterval) Prod.fst x.tangle.w t ∧
    q.phase (W.body.innerCollar t) = x.phase t.1

theorem admissibleDepth (q : PhasedFilling K W x) : ∀ᶠ d in startFilter, AdmissibleDepth q d := by
  obtain ⟨d, hd⟩ := q.collar
  obtain ⟨e, he⟩ := q.ends
  obtain ⟨u, hu⟩ := W.toCollaredPiece.avoid (balls_compact q.diagram.list)
  refine eventually_startFilter.mpr ⟨min u (min d e), fun _ hh => ⟨_, hh, fun t ht => ?_⟩⟩
  obtain ⟨ht, h⟩ := lt_min_iff.mp ht
  obtain ⟨hd', he'⟩ := lt_min_iff.mp h
  refine ⟨fun i hi hi' => ?_, hd _ hd', he _ he'⟩
  exact (not_lt_of_ge (show t.2.val ≤ u.val from ht.le))
    ((hu _ (mem_balls.mpr ⟨i, hi, hi'⟩)).trans_eq (W.toCollaredPiece.interiorDepth_innerCollar ..))

variable {q : PhasedFilling K W x} {d : OpenUnit} {w : Sheet K x}

theorem AdmissibleDepth.collaredThrough (ha : AdmissibleDepth q d)
    (hb : RepresentsGerms w.val q.toPhasedDiagram) :
    CollaredThrough w d := by
  obtain ⟨e, hd, he⟩ := ha
  have hext (t : OpenUnit) (ht : t < e) (u) :
      W.body.innerCollar (u, t) ∉ openings q.diagram.list := by
    intro hm
    obtain ⟨i, hi, h⟩ := mem_balls.mp (openings_subset hm)
    exact (he _ ht).1 i hi h
  exact ⟨e, hd, fun t ht =>
    ⟨fun u => (gaugePull_mono (hb.field (show _ ∈ q.diagram.exterior from hext t ht u))).trans
      (MatchesBoundary.sep.mpr (he _ ht).2),
      fun u hu => hext t ht u (hb.centers hu)⟩⟩

theorem AdmissibleDepth.out (ha : AdmissibleDepth q d) {u} (hu : u ∈ balls q.diagram.list) :
    d.val < W.toCollaredPiece.interiorDepth u := by
  by_contra! h
  obtain ⟨e, hd, he⟩ := ha
  obtain ⟨i, hi, hu⟩ := mem_balls.mp hu
  obtain ⟨v, t, rfl⟩ := W.toCollaredPiece.interiorDepth_low (h.trans_lt d.2.2)
  rw [W.toCollaredPiece.interiorDepth_innerCollar] at h
  exact (he (v, t) ((show t ≤ d from h).trans_lt hd)).1 i hi hu

theorem AdmissibleDepth.disj (ha : AdmissibleDepth q d) :
    Disjoint (range (reversedCollar W d)) (balls q.diagram.list) :=
  Set.disjoint_left.mpr fun _ hu hv => (mem_wall_iff.mp hu).not_gt (ha.out hv)

variable {a : WireMovie K x y} {v : Sheet K y}

namespace Inserted

theorem wall_frame (i : Inserted d a w v) :
    pullFrame (CollarDomain W.toCollaredPiece) (reversedCollar W d) v.val.w = a.val.w :=
  congrArg Field.frame i.frameData

theorem wall_phase (i : Inserted d a w v) :
    v.val.u ∘ reversedCollar W d = a.val.u :=
  (div_one _).symm.trans (congrArg Field.phase i.frameData)

theorem out_frame (i : Inserted d a w v) :
    EqOn v.val.w w.val.w (range (reversedCollar W d))ᶜ :=
  fun _ hu => congrArg Fiber.frame (i.out hu)

theorem out_phase (i : Inserted d a w v) :
    EqOn v.val.u w.val.u (range (reversedCollar W d))ᶜ :=
  fun _ hu => congrArg Fiber.phase (i.out hu)

end Inserted

variable {p : PhasedFilm K x y} {u : PhasedFilling K W y}

theorem compatible_apply (ha : RepresentsGerms a.val p.toPhasedDiagram)
    (hw : RepresentsGerms w.val q.toPhasedDiagram)
    (ap : Applied p q u) :
    ∃ d, CollaredThrough w d ∧ ∀ v, Inserted d a w v → RepresentsGerms v.val u.toPhasedDiagram := by
  obtain ⟨d, e, hde, ok, out, out', l, list, hs, back_p, phase_p⟩ := ap
  refine ⟨d, AdmissibleDepth.collaredThrough ⟨e, hde, ok⟩ hw, fun v i => ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext b
    by_cases hb : b ∈ range (reversedCollar W d)
    · obtain ⟨b, rfl⟩ := hb
      exact (wall_here W d b).cancel.mp
        (congrFun (back_p.symm.trans (ha.frame.trans i.wall_frame.symm)) b)
    exact (out hb).trans ((congrFun hw.frame b).trans (i.out_frame hb).symm)
  · rw [list, List.map_append, i.pins, ← hw.labeledGerms, ← ha.labeledGerms]
    exact congrArg (· ++ _) (toGerms_map (U := CylinderMovie.cylinder (BoundaryChamber W))
        (V := Interior W) hs).symm
  · intro b hb
    change b ∉ openings u.diagram.list at hb
    rw [list, openings_append, ← openings_map hs] at hb
    by_cases hin : b ∈ range (reversedCollar W d)
    · obtain ⟨b, rfl⟩ := hin
      exact (congrFun i.wall_phase b).trans
        ((ha.phase (show b ∉ openings p.diagram.list from fun h => hb (.inl ⟨_, h, rfl⟩))).trans
          (congrFun phase_p b))
    exact (i.out_phase hin).trans ((hw.phase (show b ∉ openings q.diagram.list from fun h =>
      hb (.inr h))).trans (out' hin).symm)

variable {q' : PhasedDiagram h K (fillingDomain W)}

theorem closed_and_ends (p : PhasedFilling K W x) :
    IsClosed p.diagram.exteriorSurface ∧ (scope x).ends (markOfDiagram p.toPhasedDiagram) := by
  refine ⟨p.tight.1, ?_⟩
  obtain ⟨d, hd⟩ := p.collar
  obtain ⟨e, he⟩ := p.ends
  exact eventually_startFilter.mpr ⟨min d e, fun t ht u => MatchesBoundary.sep.mpr
    ⟨hd _ (lt_min_iff.mp ht).1, he _ (lt_min_iff.mp ht).2⟩⟩

def fillingOfClosedAndEnds (hq : IsClosed q'.diagram.exteriorSurface ∧ (scope x).ends (markOfDiagram q')) :
    PhasedFilling K W x where
  toPhasedDiagram := q'
  tight := ⟨hq.1, by have : CompactSpace W.toCollaredPiece.X := W.cell.compact; exact isClosed_closure.isCompact⟩
  collar :=
    let ⟨_, h⟩ := eventually_startFilter.mp hq.2
    ⟨_, fun b hb => (MatchesBoundary.sep.mp (h b.2 hb b.1)).1⟩
  ends :=
    let ⟨_, h⟩ := eventually_startFilter.mp hq.2
    ⟨_, fun b hb => (MatchesBoundary.sep.mp (h b.2 hb b.1)).2⟩

end

end OAI.Geometry.Skein.BoundaryAction

namespace OAI.Geometry.Skein.BoundaryAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

def sheetPresentation (K : BallOperations) (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :
    DiagramPresentation (scope x) (I := PhasedFilling K W x) PhasedFilling.toPhasedDiagram :=
  ⟨rfl, closed_and_ends, fun p => fillingOfClosedAndEnds p.property, fun _ => rfl, fun _ => rfl⟩

variable [BallRealization]

section applied

variable {d : OpenUnit} {a : WireMovie K x y} {w : Sheet K x} {v : Sheet K y}
variable {p : PhasedFilm K x y} {q : PhasedFilling K W x}

private lemma witness
    (l : List (LabeledBall K (Interior W))) (hi : l.map toGerm = v.val.labeledGerms)
    (pair : l.Pairwise LabelledBall.Disjoint) (cone : ∀ i ∈ l, Cone i v.val.w) :
    ∃ p : PhasedFilling K W y, RepresentsGerms v.val p.toPhasedDiagram ∧ p.phase = v.val.u ∧
      p.diagram.list = l := by
  obtain ⟨b, hb⟩ := BallRealization.realize v.thick
  let c : TangleCategory.Filling K (fillingDomain W) := ⟨v.val.w, hb.frame ▸ b.neat, l, pair, cone⟩
  have hc : Realizes v.val c := ⟨rfl, hi⟩
  let p : PhasedDiagram h K (fillingDomain W) :=
    ⟨c, v.val.u, BallRealization.framingCondition v.thick hc⟩
  have ok : IsClosed p.diagram.exteriorSurface ∧ (scope y).ends (markOfDiagram p) :=
    ⟨BallRealization.closed v.thick hc, v.ends⟩
  exact ⟨fillingOfClosedAndEnds ok, ⟨hc, fun _ _ => rfl⟩, rfl, rfl⟩

theorem Inserted.applied (i : Inserted d a w v)
    (ha : RepresentsGerms a.val p.toPhasedDiagram) (ea : p.phase = a.val.u)
    (hw : RepresentsGerms w.val q.toPhasedDiagram) (ew : q.phase = w.val.u)
    (hq : AdmissibleDepth q d) :
    ∃ u : PhasedFilling K W y, RepresentsGerms v.val u.toPhasedDiagram ∧ Applied p q u := by
  let l := p.diagram.list.map (postLabeledBall (collarEmbedding W d))
  have hs : p.diagram.Sends (W' := fillingDomain W) (reversedCollar W d) l :=
    sends_postLabeledBall (collarEmbedding W d) p.diagram.list
  have hi : (l ++ q.diagram.list).map toGerm = v.val.labeledGerms := by
    rw [List.map_append, i.pins, hw.labeledGerms, ← ha.labeledGerms]
    exact congrArg (· ++ _) (toGerms_map (U := CylinderMovie.cylinder (BoundaryChamber W))
        (V := Interior W) hs).symm
  have pair : (l ++ q.diagram.list).Pairwise LabelledBall.Disjoint := by
    refine List.pairwise_append.mpr ⟨pairwise_postLabeledBall _ p.diagram.pair, q.diagram.pair,
        fun j hj k hk => ?_⟩
    refine hq.disj.mono ?_ (fun _ h => mem_balls.mpr ⟨k, hk, h⟩)
    intro z hz
    have hm : z ∈ balls l := mem_balls.mpr ⟨j, hj, hz⟩
    rw [← balls_map hs] at hm
    exact image_subset_range _ _ hm
  have cone (j) (hj : j ∈ l ++ q.diagram.list) : Cone j v.val.w := by
    rcases List.mem_append.mp hj with hj|hj
    · obtain ⟨j, hjp, rfl⟩ := List.mem_map.mp hj
      apply (cone_postLabeledBall_iff _).mp
      change Cone j (pullFrame (CollarDomain W.toCollaredPiece) (reversedCollar W d) _)
      rw [i.wall_frame, ← ha.frame]
      exact p.diagram.collar j hjp
    · have hc : Cone j w.val.w := hw.frame ▸ (show Cone j q.diagram.w from q.diagram.collar j hj)
      refine hc.germ fun z hz => ?_
      have hm := hq.out (mem_balls.mpr ⟨j, hj, hz⟩)
      filter_upwards [W.toCollaredPiece.interiorDepth_continuous.continuousAt
          (lt_mem_nhds hm)] with z hz
      exact (i.out_frame (fun h => (mem_wall_iff.mp h).not_gt hz)).symm
  obtain ⟨u, hb, eu, el⟩ := witness _ hi pair cone
  obtain ⟨e, hd, he⟩ := hq
  refine ⟨u, hb, d, e, hd, he, ?_, ?_, l, el, hs, ?_, ?_⟩
  · rw [hb.frame, hw.frame]; exact i.out_frame
  · rw [eu, ew]; exact i.out_phase
  · rw [ha.frame, hb.frame]; exact i.wall_frame.symm
  · rw [ea, eu]; exact i.wall_phase.symm

end applied

variable [HasMovieOperations] {P : GradedEvaluation R}

theorem BoundaryEvaluation.evaluates (I : MovieAction K h W) (rr : ReparamRefl K)
    (T : BoundaryEvaluation P W H) :
    ∃ t : FillingEvaluation R W H, LocalEvaluation T t := by
  choose f pays same using fun x => (sheetPresentation K x).to_respectsBallRelations rr (T.sheetEvaluation x).honest
  refine ⟨⟨fun {x} => f x, ?_, pays, ?_⟩, fun {x} => same x⟩
  · intro x q
    obtain ⟨w, h⟩ := (sheetPresentation K x).to_generator q
    rw [← same x w q h, ← BallRealization.degree h.toRealizes]
    exact (T.sheetEvaluation x).degree w
  · intro x y p q u hap
    obtain ⟨w, hw⟩ := (sheetPresentation K x).to_generator q
    obtain ⟨a, ha⟩ := (moviePresentation K x y).to_generator p
    obtain ⟨d, hd, h⟩ := compatible_apply ha hw hap
    obtain ⟨v, hv⟩ := I.fill a w d hd
    rw [← same y v u (h v hv), ← P.via a p ha, ← same x w q hw]
    exact T.eval_inserted hv

theorem boundaryEvaluation (I : MovieAction K h W) (rr : ReparamRefl K) (P : GradedEvaluation R)
    (t : FillingEvaluation R W H) :
    ∃ T : BoundaryEvaluation P W H, LocalEvaluation T t := by
  choose f honest same using fun x => (sheetPresentation K x).to_respectsRelations rr (t.respectsRelations x)
  let q (x) : SheetEvaluation K H x := ⟨f x, honest x, fun w => by
    obtain ⟨p, h, _⟩ := (sheetPresentation K x).to_ballDiagram w
    rw [same x w p h, BallRealization.degree h.toRealizes]
    exact t.degree p⟩
  refine ⟨⟨q, ?_⟩, fun {x} => same x⟩
  intro x y d a w v hv
  suffices SheetEvaluation.PreservesInsertion P (q x) (q y) a w from this.eval_inserted I hv
  obtain ⟨p, ha, ea⟩ := (moviePresentation K x y).to_ballDiagram a
  obtain ⟨b, hw, ew⟩ := (sheetPresentation K x).to_ballDiagram w
  obtain ⟨d, hd⟩ := (admissibleDepth b).exists
  refine ⟨d, hd.collaredThrough hw, fun v hv => ?_⟩
  obtain ⟨u, hu, ap⟩ := hv.applied ha ea hw ew hd
  change f y v = _ ▷ f x w
  rw [same y v u hu, same x w b hw, P.via a p ha]
  exact t.eval_action _ _ _ ap

end

end OAI.Geometry.Skein.BoundaryAction
