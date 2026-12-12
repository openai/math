import OAI.Geometry.Skein.BallGerm.GaugeDeformation
import OAI.Geometry.Skein.BallGerm.IsotopyExtension
import OAI.Geometry.Skein.BallGerm.PhaseExtension

/-!
A filling inside one input ball gives a local replacement in the surrounding diagram. The resulting
evaluation respects permutations and the skein relations.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

variable {J : FramedLink}

namespace NestedBalls

variable (i : LabeledBall K W) (d : BallOperation K J) (j : Fin d.n)
open Metric

lemma chart_positive (b : EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace)) {x}
    (hx : x ∈ b.chart.source) :
    Manifold.Orientation.PreservesOrientationAt standard standard b.chart x := by
  have h := (Manifold.Orientation.posOn_iff ..).mp b.preserves_orientation
  rw [Manifold.Orientation.ofOrientedChart_standard] at h
  exact h x hx

private lemma covers {x} (hx : x ∈ closedDisk 4) :
    (d.d.ball j).chart x ∈ i.c.source :=
  i.covers (ball_subset_closedBall (d.d.interior j ⟨_, hx, rfl⟩))

def inputBall : LabeledBall K W where
  c := (d.d.ball j).chart.trans i.c
  covers := fun _ hx => ⟨(d.d.ball j).disk_subset_source hx, covers i d j hx⟩
  pos _ hx :=
    let p := (chart_positive _ hx.1).comp (hole_positive i.toInputBall hx.2)
    ⟨p.regular, p.preserves⟩
  lbl := ⟨d.l j, d.g j, d.input j⟩

lemma inputBall_inside : (inputBall i d j).body ⊆ i.opening := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, d.d.interior j ⟨x, hx, rfl⟩, rfl⟩

lemma inputBall_pair {k} (hne : j ≠ k) : (inputBall i d j).Disjoint (inputBall i d k) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact disjoint_left.mp (d.d.disjoint_balls hne) ⟨x, hx, rfl⟩
    ⟨y, hy, i.c.injOn (covers i d k hy) (covers i d j hx) e⟩

lemma collar {x} (hx : x ∈ closedDisk 4) :
    pullFrame (TangleCategory.Euclidean 4) (B := TangleCategory.Euclidean 4)
      (d.d.ball j).chart d.d.surface.frame =ᶠ[𝓝 x] (d.l j).cone.frame := by
  by_cases h : x = 0
  · subst x
    filter_upwards [closedBall_mem_nhds (0 : AmbientSpace) zero_lt_one] with y hy
    by_cases h : y = 0
    · subst y
      have e : d.d.surface.frame ((d.d.ball j).chart 0) = 0 :=
        d.d.surface.frame_zero_off_support _ (d.d.center_not_mem j)
      rw [(d.l j).cone.frame_zero_off_support _ (d.l j).zero_not_mem_cone, pullFrame, e,
        ContinuousLinearMap.zero_comp]
    exact (d.d.collar j y hy h).self_of_nhds
  exact d.d.collar j x hx h

variable {w : Frame W.toOpenManifold}

lemma inputBall_cone (h : EqOn (pullFrame (TangleCategory.Euclidean 4) i.c w) d.d.surface.frame
      (disk 4)) :
    Cone (inputBall i d j) w := by
  intro x hx
  have g := LocalDiffeoAt.smoothAt (chart_positive _ ((d.d.ball j).disk_subset_source hx)).regular
  refine (g.pullFrame_near (localDiffeoAt_partialDiffeo i.c (covers i d j hx)).smoothAt
      w).symm.trans
    (EventuallyEq.trans ?_ (collar d j hx))
  filter_upwards [g.continuous (isOpen_ball.mem_nhds (d.d.interior j ⟨x, hx, rfl⟩))]
    with y hy using pullFrame_mono (h hy)

def inputBalls := (List.finRange d.n).map (inputBall i d)

lemma compatibleBalls (h : EqOn (pullFrame (TangleCategory.Euclidean 4) i.c w) d.d.surface.frame
      (disk 4)) :
    CompatibleBalls w (inputBalls i d) where
  pair := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h => inputBall_pair i d _ h))
  cone := by
    intro j hj; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    exact inputBall_cone i d j h

lemma items : d.Items i.c (inputBalls i d) := by
  apply List.forall₂_map_right_iff.mpr
  apply List.Forall₂.imp _ (R := (· = ·)) (by rw [List.forall₂_eq_eq_eq])
  rintro j _ rfl
  exact ⟨rfl, fun _ _ => .rfl⟩

variable {d} {m : List (LabeledBall K W)}

lemma sends (h : d.Items i.c m) :
    List.Forall₂ (LabelledBall.Reparametrization id) (inputBalls i d) m :=
  List.forall₂_map_left_iff.mpr (h.imp (fun _ _ h => ⟨h.1.symm, h.2⟩))

lemma toGerms (h : d.Items i.c m) : m.map toGerm = inputGerms i d := by
  rw [← toGerms_map (sends i h), LabeledGerm.map_id, List.map_id, inputBalls, List.map_map]
  rfl

lemma inside (h : d.Items i.c m) : balls m ⊆ i.opening := by
  rw [← balls_map (sends i h), image_id]
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_balls.mp hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  exact inputBall_inside i d j hx

end NestedBalls

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

variable {a : GermDiagram K W}
open scoped unitInterval

lemma PhaseDeformation.homotopy_off_centers {r} (hr : PhaseDeformation h a r) {s : Set W.X}
    (hs : s ⊆ a.centersᶜ)
    {u v : W.X → Circle} (he : EqOn (r 1 * u) v s) : PhaseEquivalentOn s u v := by
  classical
  let f (z : I × W.X) := r z.1 z.2
  have fz (x) : f (0, x) = 1 := congrFun hr.start x
  have cf : ContinuousOn f (Prod.snd ⁻¹' s) :=
    fun z hz => ((hr.cts z.2 (hs hz) z.1).comp (f := fun z : I × W.X => ((z.1 : ℝ), z.2))
      (by fun_prop)).continuousWithinAt
  obtain ⟨g, cg, e⟩ := Line.log_time (fun _ _ => id) cf (fun x _ => fz x)
  have ce (t) : ContinuousOn (fun x => g (t, x)) s :=
    cg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ => id)
  have e' (t x) (hx : x ∈ s) : Circle.exp (g (t, x)) = f (t, x) := e hx
  refine ⟨fun x => if x ∈ s then g (1, x) - g (0, x) else 0,
    ((ce 1).sub (ce 0)).congr (fun _ hx => ite_eq_left hx), ?_, ?_⟩
  · obtain ⟨_, cp, sm⟩ := mem_cocompact.mp hr.small
    refine ⟨_, cp, fun x hx => by_contradiction fun n => hx ?_⟩
    dsimp only
    split_ifs with m
    · have c : Continuous (fun t => g (t, x)) :=
        cg.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => m)

      refine sub_eq_zero.mpr (congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq c
        continuous_const ?_ 0 rfl) 1)
      funext t
      rw [comp_apply, comp_apply, e' _ _ m, e' _ _ m, fz]
      exact sm n _
    · rfl
  · intro x hx
    dsimp only
    rw [ite_eq_left hx, Circle.exp_sub, e' _ _ hx, e' _ _ hx, fz, div_one]
    exact he hx

lemma PhaseDeformation.motion {r} (hr : PhaseDeformation h a r) (ha : Admissible h L a) :
    Motion h L a (changePhase a (r 1)) := by
  apply Motion.of_all _ (by rw [hr.start, changePhase_one]) rfl (hr.diagramFamily ha)
  filter_upwards [hr.small] with x hx t
  refine Fiber.ext rfl ?_
  exact show r t x * a.u x = _ from by rw [hx,one_mul]

lemma compatibleBalls_ballDiagram (flat : D.L = 1) {a : BallGerm.Generator K D} {l}
    (ht : CompatibleBalls a.val.w l) (he : l.map toGerm = a.val.labeledGerms) :
    ∃ p : DiagramFamilyBallDiagram K D, RepresentsGerms a.val p.val ∧
      p.val.phase = a.val.u ∧ p.val.diagram.list = l := by
  have ha : Admissible h 1 a.val := flat ▸ a.prop.1
  have r : Realizes a.val (ht.toFilling ha.regularOffCenters) := ⟨rfl, he⟩
  exact ⟨⟨⟨_, _, r.framingCondition ha⟩, r.closed ha, a.prop.2⟩, ⟨r, fun _ _ => rfl⟩, rfl, rfl⟩

lemma CompatibleBalls.post {w} (e : Manifold.Collars.OrientedEmbedding W W)
    {l : List (LabeledBall K W)}
    (h : CompatibleBalls (pullFrame W.toOpenManifold e.f w) l) :
    CompatibleBalls w (l.map (postLabeledBall e)) where
  pair := pairwise_postLabeledBall e h.pair
  cone := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact (cone_postLabeledBall_iff e).mp (h.cone i hi)

namespace MotionInvariance

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : DiagramFamilyBallDiagram K D → V} {p q : DiagramFamilyBallDiagram K D}
    (flat : D.L = 1) (hv : EnhancedSewing.RespectsRelations Subtype.val v)
include flat hv

lemma eq_of_transport {c : ℝ → GermDiagram K W} {s : AmbientIsotopy W}
    (hc : FollowsIsotopy h D.L c s)
    (hp : RepresentsGerms (c 0) p.val) (hq : RepresentsGerms (c 1) q.val)
    (he : p.val.diagram.Sends (s.e 1).f q.val.diagram.list) : v p = v q := by
  obtain ⟨r, hr, m⟩ :=
    (show IsotopyGauge h D.L s 1 from flat.symm ▸ IsotopyGauge.one).phaseDeformation hc
  let a := changePhase (c 0) (r 1)
  have mo : Motion h D.L (c 0) a := hr.motion (hc.admissible 0)
  have ha : Admissible h 1 a := flat ▸ mo.last
  have ea : D.ends a.field := D.change p.prop.2 (hp.tail.symm.trans mo.tail_eq)
  have i : Realizes a p.val.diagram := ⟨hp.frame, hp.labeledGerms⟩
  let p' : DiagramFamilyBallDiagram K D :=
    ⟨⟨p.val.diagram, a.u, i.framingCondition ha⟩, p.prop.1, by
      change D.ends (makeField p.val.diagram.w a.u)
      rw [i.frame]; exact ea⟩

  refine (hv.phaseEquiv p p' rfl (hr.homotopy_off_centers hp.exterior
    (fun x hx => congrArg (r 1 x * ·) (hp.phase hx).symm))).trans (hv.isotopy p' q ?_)
  refine ⟨s.diffeomorphAt, s.start, s.roll.smooth, s.roll.support, ?_, he, ?_⟩
  · rw [hq.frame]; exact hp.frame.trans (hc.frame 1).symm
  intro x hx
  have hy : (s.e 1).f x ∈ q.val.diagram.exterior := by
    rw [Filling.exterior_openings, ← openings_map he, mem_compl_iff, (s.e 1).inj.mem_set_image]
    exact hx
  refine (hq.phase hy).symm.trans ?_
  have e : (c 1).u ((s.e 1).f x) / 1 = a.u x := congrArg Fiber.phase (congrFun (m 1) x)
  rw [div_one] at e; exact e

lemma equal (ha : Admissible h D.L a) (hp : RepresentsGerms a p.val)
    (hq : RepresentsGerms a q.val) :
    v p = v q := by
  obtain ⟨s, k, h, e⟩ :=
    hp.compatibleBalls.align hq.compatibleBalls (hp.labeledGerms.trans hq.labeledGerms.symm)
  rw [hp.labeledGerms] at h
  exact eq_of_transport flat hv (c := fun _ => a)
    ⟨ha.const, Eventually.of_forall (fun _ _ => rfl), h.labeledGerms ha.fits, k⟩ hp hq e

lemma chain {b} (mo : Relation.ReflTransGen (AmbientMotion h D.L) a b)
    (ha : Admissible h D.L a) (hp : RepresentsGerms a p.val) (hq : RepresentsGerms b q.val) :
    v p = v q := by
  induction mo using Relation.ReflTransGen.head_induction_on generalizing p with
  | refl => exact equal flat hv ha hp hq
  | head e _ ih =>
    obtain ⟨s, c, hc, rfl, rfl⟩ := e
    let d : BallGerm.Generator K D := ⟨c 1, hc.admissible 1, D.change p.prop.2
      (hp.tail.symm.trans hc.motion.tail_eq)⟩
    have m := sends_postLabeledBall (s.e 1) p.val.diagram.list
    obtain ⟨p', hp', _, e⟩ := compatibleBalls_ballDiagram flat (a := d)
      (CompatibleBalls.post (s.e 1) ((hc.frame 1).symm ▸ hp.compatibleBalls))
      ((toGerms_map m).symm.trans (by rw [hp.labeledGerms]; exact (hc.labeledGerms 1).symm))
    exact (eq_of_transport flat hv hc hp hp' (e.symm ▸ m)).trans (ih (hc.admissible 1) hp')

lemma exists_germSetoid_grading : ∃ f, CompatibleEvaluation f v := by
  choose p h using make_ballDiagram (K := K) flat
  exact ⟨fun a => v (p a), fun a _ => equal flat hv a.prop.1 (h a)⟩

lemma motion {f} (he : CompatibleEvaluation f v) {a b : BallGerm.Generator K D}
    (m : Motion h D.L a.val b.val) :
    f a = f b := by
  obtain ⟨p, hp⟩ := make_ballDiagram flat a
  obtain ⟨q, hq⟩ := make_ballDiagram flat b
  rw [he _ _ hp, he _ _ hq]
  exact chain flat hv (isotopyAndCompression.isotopy _ _ _ _ _ _ m) a.prop.1 hp hq

end MotionInvariance

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

variable {w : Frame W.toOpenManifold} {l m r : List (LabeledBall K W)} {i : LabeledBall K W}
    {J : FramedLink} {g : Bidegree} {kt : InputBall (fillingAmbient W)} {x : K.Label J g}

lemma CompatibleBalls.middle :
    CompatibleBalls w (l ++ i :: r) ↔ Cone i w ∧ CompatibleBalls w (l ++ r) ∧
      Disjoint i.body (balls (l ++ r)) := by
  rw [← cons]
  exact ⟨fun h => h.perm List.perm_middle, fun h => h.perm List.perm_middle.symm⟩

lemma CompatibleBalls.compatibleGerms :
    CompatibleBalls w (l ++ m ++ r) ↔ CompatibleBalls w m ∧ CompatibleBalls w (l ++ r) ∧
      Disjoint (balls m) (balls (l ++ r)) := by
  rw [← append]
  have e : (l ++ m ++ r).Perm (m ++ (l ++ r)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  exact ⟨fun h => h.perm e, fun h => h.perm e.symm⟩

lemma CompatibleBalls.replace {w'} (h : CompatibleBalls w (l ++ i :: r))
    (e : EqOn w w' i.openingᶜ) (hm : CompatibleBalls w' m) (mi : balls m ⊆ i.body) :
    CompatibleBalls w' (l ++ m ++ r) := by
  obtain ⟨_, hl, d⟩ := middle.mp h
  refine compatibleGerms.mpr ⟨hm, hl.germ ?_, d.mono_left mi⟩
  intro x hx
  filter_upwards [i.compact_body.isClosed.isOpen_compl.mem_nhds
    (disjoint_right.mp d hx)] with y hy using e (fun h => hy (i.opening_subset h))

lemma CompatibleBalls.isolatedBall {a : GermDiagram K W} (h : CompatibleBalls a.w (l ++ i :: r))
    (e : (l ++ i :: r).map toGerm = a.labeledGerms) :
    IsolatedBall a (l.map toGerm) i (r.map toGerm) := by

  obtain ⟨hi, _, d⟩ := middle.mp h
  refine ⟨by rw [← e, List.map_append, List.map_cons], ?_, hi⟩
  rw [← List.map_append]
  exact d.mono_right ((centers_toGerms _).trans openings_subset)

lemma IsolatedBall.compatibleBalls {a : GermDiagram K W} {p q} (ha : Admissible h L a)
    (h : IsolatedBall a p i q) :
    ∃ l r, CompatibleBalls a.w (l ++ i :: r) ∧ l.map toGerm = p ∧ r.map toGerm = q := by
  have s : (p ++ q).Sublist a.labeledGerms :=
    h.labeledGerms.symm ▸ ((List.Sublist.refl q).cons (toGerm i)).append_left _
  obtain ⟨m, hm, e, d⟩ := CompatibleBalls.thicken (ha.distinctCenters.sublist (s.map _))
    (fun j hj => ha.fits j (s.subset hj)) i.compact_body.isClosed.isOpen_compl
    (fun _ hx => disjoint_right.mp h.disjointCenters hx)
  obtain ⟨l, r, rfl, el, er⟩ := List.map_eq_append_iff.mp e
  exact ⟨l, r, CompatibleBalls.middle.mpr ⟨h.cone, hm, disjoint_right.mpr d⟩, el, er⟩

lemma signedPermutation_ballDiagram {p : DiagramFamilyBallDiagram K D}
    (hp : p.val.diagram.list = relist l r kt x)
    (y : K.Label J g) :
    ∃ q : DiagramFamilyBallDiagram K D, q.val.diagram.list = relist l r kt y ∧
      q.val.diagram.w = p.val.diagram.w ∧ q.val.phase = p.val.phase := by
  have h := CompatibleBalls.of_filling p.val.diagram
  rw [hp] at h
  have hy : CompatibleBalls p.val.diagram.w (relist l r kt y) := by
    have t := CompatibleBalls.middle.mp h
    exact CompatibleBalls.middle.mpr t

  let b := hy.toFilling p.val.diagram.neat
  have e : b.exterior = p.val.diagram.exterior := by
    rw [Filling.exterior_openings, Filling.exterior_openings, hp]
    change (openings (relist l r kt y))ᶜ = _
    simp only [relist, openings_append, openings_cons]
  refine ⟨⟨⟨b, p.val.phase, ?gloss⟩, ?cl, p.prop.2⟩, rfl, rfl, rfl⟩
  case gloss => rw [e]; exact p.val.compatiblePhase
  case cl =>
    change IsClosed b.exteriorSurface
    rw [Filling.exteriorSurface, e]; exact p.prop.1

lemma ReparamRefl.middle (rr : ReparamRefl K) {j} (h : i.Reparametrizes j) :
    List.Forall₂ LabelledBall.Reparametrizes (l ++ i :: r) (l ++ j :: r) := by
  induction l with
  | cons _ _ ih => exact .cons (rr _ _) ih
  | nil =>
    apply List.Forall₂.cons h
    induction r with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (rr _ _) ih

namespace DescendEvaluation

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : DiagramFamilyBallDiagram K D → V} {f : BallGerm.Generator K D → V}
    {a b c : BallGerm.Generator K D}
    (flat : D.L = 1) (rr : ReparamRefl K)
    (hv : EnhancedSewing.RespectsRelations Subtype.val v) (he : CompatibleEvaluation f v)
include flat rr hv he

lemma localReplacement {p : DiagramFamilyBallDiagram K D}
    (hp : p.val.diagram.list = l ++ i :: r) (wp : p.val.diagram.w = a.val.w)
    (up : p.val.phase = a.val.u)
    (h : LocalReplacement a.val (l.map toGerm) i (r.map toGerm) b.val) :
    v p = f b := by
  obtain ⟨e, _, pin, refit⟩ := h
  have ep : p.val.diagram.exterior ⊆ i.openingᶜ :=
    p.val.diagram.exterior_avoids (by simp [hp])
  have ew : EqOn p.val.diagram.w b.val.w i.openingᶜ :=
    wp.symm ▸ (show EqOn a.val.w b.val.w i.openingᶜ from fun _ hx => congrArg Fiber.frame (e hx))
  have eu : EqOn p.val.phase b.val.u p.val.diagram.exterior := by
    rw [up]; exact fun _ hx => congrArg Fiber.phase (e (ep hx))
  have ht := CompatibleBalls.of_filling p.val.diagram
  rw [hp] at ht
  cases refit with
  | plug j d el state =>
    have s := NestedBalls.items i d
    obtain ⟨q, hq, uq, lq⟩ := compatibleBalls_ballDiagram flat (a := b)
      (ht.replace ew (NestedBalls.compatibleBalls i d state) ((NestedBalls.inside i s).trans i.opening_subset))
      (by rw [List.map_append, List.map_append, NestedBalls.toGerms i s, pin])

    rw [he b q hq]
    apply hv.insert
    · unfold PhasedDiagram.PhaseEqOnExterior; rw [uq]; exact eu
    exact ⟨l,r,_,i.toInputBall,j,d,by rw [← el]; exact hp,lq,s,
      hq.frame.symm ▸ ew, hq.frame.symm ▸ state⟩
  | reparam j h cone =>
    have ht' := ht.replace ew (CompatibleBalls.single.mpr cone)
      (by simp [balls_cons, balls_nil, h.1])
    rw [List.append_assoc, List.singleton_append] at ht'
    obtain ⟨q, hq, uq, lq⟩ := compatibleBalls_ballDiagram flat (a := b) ht' (by simp [pin])
    rw [he b q hq]
    apply hv.reparametrize
    · unfold PhasedDiagram.PhaseEqOnExterior; rw [uq]; exact eu
    · rw [hp, lq]; exact rr.middle h
    rw [hq.frame]; exact ew.mono ep

lemma edit {α β} (h : Edit a.val kt α β b.val c.val) :
    f a = α • f b + β • f c := by
  obtain ⟨_, _, J, g, x, y, pa, hx, hy⟩ := h
  obtain ⟨l, r, t, rfl, rfl⟩ := pa.compatibleBalls a.prop.1
  obtain ⟨p, hp, up, lp⟩ := compatibleBalls_ballDiagram flat (a := a) t
    (by rw [List.map_append, List.map_cons, pa.labeledGerms])
  obtain ⟨q, lq, wq, uq⟩ := signedPermutation_ballDiagram lp x
  obtain ⟨s, ls, ws, us⟩ := signedPermutation_ballDiagram lp y

  rw [he a p hp,
    ← localReplacement flat rr hv he lq (wq.trans hp.frame) (uq.trans up) hx,
    ← localReplacement flat rr hv he ls (ws.trans hp.frame) (us.trans up) hy]
  exact hv.linearInLabel p q s l r kt J g x y α β (fun _ _ => congrFun uq.symm _)
    (fun _ _ => congrFun us.symm _) wq.symm ws.symm lp lq ls

omit rr in
lemma swap {α} (h : Swap a.val α b.val) : f a = α • f b := by
  obtain ⟨e, _, _, _, _, pa, pb, rfl⟩ := h
  obtain ⟨m, t, em, _⟩ :=
    CompatibleBalls.thicken a.prop.1.distinctCenters a.prop.1.fits isOpen_univ (subset_univ _)
  obtain ⟨p, hp, up, lp⟩ := compatibleBalls_ballDiagram flat (a := a) t em
  obtain ⟨l, _, rfl, rfl, e₀⟩ := List.map_eq_append_iff.mp (em.trans pa)
  obtain ⟨i, _, rfl, rfl, e'⟩ := List.map_eq_cons_iff.mp e₀
  obtain ⟨j, r, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e'
  have ew : a.val.w = b.val.w := congrArg Field.frame e
  have eu : a.val.u = b.val.u := congrArg Field.phase e
  rw [ew] at t
  obtain ⟨q, hq, uq, lq⟩ := compatibleBalls_ballDiagram flat (a := b)
    (t.perm ((List.Perm.swap j i r).append_left l)) (by simp [pb])
  rw [he _ _ hp, he _ _ hq]
  exact hv.gradedSwap p q l r i j (fun _ _ => congrFun (up.trans (eu.trans uq.symm)) _)
    (hp.frame.trans (ew.trans hq.frame.symm)) lp lq

theorem respectsRelations : BallGerm.RespectsRelations f where
  motion := MotionInvariance.motion flat hv he
  edit := edit flat rr hv he
  swap := swap flat hv he

omit he in
theorem exists_respectsRelations :
    ∃ f, BallGerm.RespectsRelations f ∧ CompatibleEvaluation f v := by
  obtain ⟨f, h⟩ := MotionInvariance.exists_germSetoid_grading flat hv
  exact ⟨f, respectsRelations flat rr hv h, h⟩

end DescendEvaluation

end

end OAI.Geometry.Skein.BallGerm
