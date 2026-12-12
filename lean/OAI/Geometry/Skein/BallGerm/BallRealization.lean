import OAI.Geometry.Skein.BallGerm.NestedBalls

/-!
Nested replacement, reparametrization and phase homotopy are compatible with the realization of germ
diagrams by labeled balls.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {f : BallGerm.Generator K D → Z}
    {a b : BallGerm.Generator K D}

private lemma localReplacement_eq (hf : BallGerm.RespectsRelations f) {l i r}
    (pa : IsolatedBall a.val l i r)
    (hb : LocalReplacement a.val l i r b.val) : f a = f b := by
  have e : Edit a.val i.toInputBall 1 0 b.val b.val :=
    ⟨l, r, _, _, i.lbl.x, i.lbl.x, by rw [one_smul, zero_smul, add_zero]; exact pa, hb, hb⟩
  simpa only [one_smul, zero_smul, add_zero] using hf.edit e

structure BallReplacement (w : Frame W.toOpenManifold) (i : LabeledBall K W)
    (m : List (LabeledBall K W)) :
    Prop where
  bodies : balls m ⊆ i.body
  openings : openings m ⊆ i.opening
  run {w'} : EqOn w w' i.opening → CompatibleBalls w' m → BallEdit i w' (m.map toGerm)

inductive NestedReplacement (w : Frame W.toOpenManifold) :
    List (LabeledBall K W) → List (LabeledBall K W) → Prop where
| nil : NestedReplacement w [] []
| cons {i m l n} : BallReplacement w i m → NestedReplacement w l n → NestedReplacement w (i :: l) (m ++ n)

variable {w : Frame W.toOpenManifold} {i j : LabeledBall K W} {p m l n : List (LabeledBall K W)}

lemma BallReplacement.reparam (e : i.Reparametrizes j) : BallReplacement w i [j] where
  bodies := by simp [balls_cons,balls_nil,e.1]
  openings := by simp [openings_cons,openings_nil,e.2.1]
  run _ h := .reparam _ e (CompatibleBalls.single.mp h)

lemma BallReplacement.plug {J : FramedLink} {d : BallOperation K J}
    (el : i.lbl = ⟨J, d.degree, d.value⟩)
    (hm : d.Items i.c m)
    (hw : EqOn (pullFrame (TangleCategory.Euclidean 4) i.c w) d.d.surface.frame (disk 4)) :
    BallReplacement w i m where
  bodies := (NestedBalls.inside i hm).trans i.opening_subset
  openings := openings_subset.trans (NestedBalls.inside i hm)
  run e _ := by
    rw [NestedBalls.toGerms i hm]
    exact .plug _ _ el (fun _ hx => (pullFrame_mono (e.symm ⟨_, hx, rfl⟩)).trans (hw hx))

namespace NestedReplacement

lemma reparam (e : List.Forall₂ LabelledBall.Reparametrizes l n) : NestedReplacement w l n := by
  induction e with
  | nil => exact .nil
  | cons h _ ih => exact cons (.reparam h) ih

lemma append_left (h : NestedReplacement w l n) (rr : ReparamRefl K) :
    NestedReplacement w (p ++ l) (p ++ n) := by
  induction p with
  | nil => exact h
  | cons i _ ih => exact cons (m := [i]) (.reparam (rr _ i)) ih

lemma refl (rr : ReparamRefl K) : NestedReplacement w l l := by
  simpa using append_left (p := l) (w := w) NestedReplacement.nil rr

lemma middle (rr : ReparamRefl K) (h : BallReplacement w i m) :
    NestedReplacement w (p ++ i :: l) (p ++ m ++ l) := by
  rw [List.append_assoc]
  exact append_left (cons h (refl rr)) rr

lemma openings (h : NestedReplacement w l n) :
    TangleCategory.openings n ⊆ TangleCategory.openings l := by
  induction h with
  | nil => exact Subset.rfl
  | cons e _ ih =>
    rw [openings_append, openings_cons]
    exact union_subset_union e.openings ih

lemma evaluation_eq_aux (hf : BallGerm.RespectsRelations f) (hg : NestedReplacement b.val.w l n)
    (ta : CompatibleBalls a.val.w (p ++ l)) (tb : CompatibleBalls b.val.w (p ++ n))
    (pa : (p ++ l).map toGerm = a.val.labeledGerms) (pb : (p ++ n).map toGerm = b.val.labeledGerms)
    (e : EqOn a.val.field b.val.field (TangleCategory.openings l)ᶜ) : f a = f b := by
  classical
  induction hg generalizing a p with
  | nil =>
    rw [openings_nil, compl_empty] at e
    exact congrArg f (Subtype.ext (GermDiagram.ext (funext (fun _ => e trivial))
          (pa.symm.trans pb)))
  | @cons i m l n hi hl ih =>
    rw [← List.append_assoc] at tb pb
    have d := (CompatibleBalls.middle.mp ta).2.2
    rw [balls_append, disjoint_union_right] at d
    let c : GermDiagram K W :=
      ⟨i.opening.piecewise b.val.field a.val.field, (p ++ m ++ l).map toGerm⟩
    have ea : EqOn a.val.field c.field i.openingᶜ := fun _ hx => (ite_eq_right hx).symm
    have eb : EqOn c.field b.val.field (TangleCategory.openings l)ᶜ := by
      intro x hx
      by_cases h : x ∈ i.opening
      · exact ite_eq_left h
      rw [← ea h]
      apply e
      rw [openings_cons, compl_union]
      exact ⟨h, hx⟩

    have gb (x) (hx : x ∈ i.body) : b.val.field =ᶠ[𝓝 x] c.field := by
      filter_upwards [(balls_compact l).isClosed.isOpen_compl.mem_nhds
        (disjoint_left.mp d.2 hx)] with y hy using eb.symm (fun hm => hy (openings_subset hm))
    have tm : CompatibleBalls c.w m :=
      (CompatibleBalls.compatibleGerms.mp tb).1.germ (fun x hx => (gb x (hi.bodies hx)).fun_comp Fiber.frame)
    have tc := ta.replace (fun _ hx => congrArg Fiber.frame (ea hx)) tm hi.bodies
    have hc : Admissible h D.L c := by
      refine ⟨tc.fits, tc.distinctCenters, ?_, ?_⟩
      · intro he; funext x
        by_cases hx : x ∈ i.body
        · exact (congrArg Fiber.phase (gb x hx).symm.eq_of_nhds).trans
            (congrFun (b.prop.1.bare he) x)
        exact (congrArg Fiber.phase (ea.symm (show x ∉ i.opening from
          fun hm => hx (i.opening_subset hm)))).trans (congrFun (a.prop.1.bare he) x)
      intro x hx
      change x ∉ centers ((p ++ m ++ l).map toGerm) at hx
      by_cases hm : x ∈ i.body
      · refine (b.prop.1.phaseCompatible x ?_).congr trivial .rfl (gb x hm)
        rw [GermDiagram.centers, ← pb, List.map_append, centers_append]
        rw [List.map_append, centers_append] at hx
        rintro (hd|hd)
        · exact hx (Or.inl hd)
        exact disjoint_left.mp d.2 hm (openings_subset (hl.openings (centers_toGerms n hd)))

      refine (a.prop.1.phaseCompatible x ?_).congr trivial .rfl ?_
      · rw [GermDiagram.centers, ← pa, List.map_append, centers_append, List.map_cons, centers_cons]
        rw [List.map_append, centers_append, List.map_append, centers_append] at hx
        rintro (hd|rfl|hd)
        · exact hx (Or.inl (Or.inl hd))
        · exact hm (i.opening_subset (center_toGerm i))
        · exact hx (Or.inr hd)
      filter_upwards [i.compact_body.isClosed.isOpen_compl.mem_nhds hm]
        with y hy using ea (fun h => hy (i.opening_subset h))
    have dc : D.ends c.field := by
      apply D.change a.prop.2
      filter_upwards [i.compact_body.compl_mem_cocompact]
        with y hy using ea (fun h => hy (i.opening_subset h))
    refine Eq.trans ?_ (ih (a := ⟨c, hc, dc⟩) tc tb rfl pb eb)
    apply localReplacement_eq hf (ta.isolatedBall pa)
    exact ⟨ea,_,by simp [c],hi.run (fun x hx =>
      congrArg Fiber.frame (gb x (i.opening_subset hx)).eq_of_nhds) tm⟩

lemma evaluation_eq (hf : BallGerm.RespectsRelations f) (h : NestedReplacement b.val.w l n)
    (ta : CompatibleBalls a.val.w l) (tb : CompatibleBalls b.val.w n)
    (pa : l.map toGerm = a.val.labeledGerms) (pb : n.map toGerm = b.val.labeledGerms)
    (e : EqOn a.val.field b.val.field (TangleCategory.openings l)ᶜ) : f a = f b :=
  evaluation_eq_aux (p := []) hf h ta tb pa pb e

end NestedReplacement

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

namespace BallEdits

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : DiagramFamilyBallDiagram K D → V} {f : BallGerm.Generator K D → V}
    {p q t : DiagramFamilyBallDiagram K D}
    {a b : BallGerm.Generator K D}

lemma nestedReplacement (hf : BallGerm.RespectsRelations f) (ha : RepresentsGerms a.val p.val)
    (hb : RepresentsGerms b.val q.val)
    (hu : p.val.PhaseEqOnExterior q.val)
    (hw : EqOn p.val.diagram.w q.val.diagram.w p.val.diagram.exterior)
    (hg : NestedReplacement q.val.diagram.w p.val.diagram.list q.val.diagram.list) :
    f a = f b := by
  rw [hb.frame] at hg
  apply hg.evaluation_eq hf ha.compatibleBalls hb.compatibleBalls ha.labeledGerms hb.labeledGerms
  intro x hx
  rw [ha.field hx, hb.field (fun h => hx (hg.openings h))]
  exact Fiber.ext (hw hx) (hu hx)

variable (flat : D.L = 1) (rr : ReparamRefl K)
    (hf : BallGerm.RespectsRelations f) (he : CompatibleEvaluation f v)
include flat rr hf he

omit he in
lemma exists_germSetoid_grading : ∃ v, CompatibleEvaluation f v := by
  choose a h using make_generator (K := K) flat
  exact ⟨fun p => f (a p), fun _ p ha =>
    nestedReplacement hf ha (h p) (fun _ _ => rfl) (fun _ _ => rfl) (NestedReplacement.refl rr)⟩

lemma plug (hu : p.val.PhaseEqOnExterior q.val) (hi : p.val.diagram.Insert q.val.diagram) :
    v p = v q := by
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨b, hb⟩ := make_generator flat q
  rw [← he _ _ ha, ← he _ _ hb]
  apply nestedReplacement hf ha hb hu
  · obtain ⟨l, r, m, i, J, d, lp, _, _, w, _⟩ := hi
    exact w.mono (p.val.diagram.exterior_avoids
      (i := labeledBall i d.value) (by rw [lp]; exact List.mem_append.mpr (.inr List.mem_cons_self)))
  obtain ⟨_, _, _, _, _, _, lp, lq, hm, _, w⟩ := hi
  rw [lp, lq]
  exact NestedReplacement.middle rr (.plug rfl hm w)

omit rr in
lemma reparam (hu : p.val.PhaseEqOnExterior q.val)
    (hl : List.Forall₂ LabelledBall.Reparametrizes p.val.diagram.list q.val.diagram.list)
    (hw : EqOn p.val.diagram.w q.val.diagram.w p.val.diagram.exterior) : v p = v q := by
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨b, hb⟩ := make_generator flat q
  rw [← he _ _ ha, ← he _ _ hb]
  exact nestedReplacement hf ha hb hu hw (.reparam hl)

omit rr in
lemma moved (m : p.val.AmbientIsotopic q.val) : v p = v q := by
  obtain ⟨e, e0, sm, sml, w, sends, u⟩ := m
  let s := AmbientIsotopy.ofRoll W { f := e, start := e0, smooth := sm, support := sml }
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨b, _, mo, r, pin⟩ :=
    (show IsotopyGauge h D.L s 1 from flat.symm ▸ IsotopyGauge.one).move a

  rw [← he _ _ ha, hf.motion mo]
  apply he
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext y
    obtain ⟨x, rfl⟩ := s.onto 1 y
    apply (place_here (s.e 1) x).cancel.mp
    exact congrFun ((w.symm.trans ha.frame).trans (congrArg Field.frame r).symm) x
  · rw [pin, ← ha.labeledGerms]; exact (toGerms_map sends).symm
  intro y hy
  obtain ⟨x, rfl⟩ := s.onto 1 y
  rw [Filling.exterior_openings, ← openings_map sends] at hy
  have hx : x ∈ p.val.diagram.exterior := fun hm => hy ⟨_, hm, rfl⟩
  have eu : b.val.u _ / 1 = a.val.u x := congrArg Fiber.phase (congrFun r x)
  rw [div_one] at eu
  exact eu.trans ((ha.phase hx).trans (u hx).symm)

omit rr in
lemma invariant_of_phase_homotopy (eqb : p.val.diagram = q.val.diagram)
    (d : PhaseEquivalentOn p.val.diagram.exterior p.val.phase q.val.phase) :
    v p = v q := by
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨r, t, e⟩ : ∃ r, PhaseDeformation h a.val r ∧
      EqOn (r 1 * p.val.phase) q.val.phase p.val.diagram.exterior := by
    cases h with
    | bare =>
      have ep :=
        ((compatiblePhase_iff (fun x _ => regularFrameAt_of_neat p.val.diagram.neat x)).mp
            p.val.compatiblePhase).1 rfl
      have eq :=
        ((compatiblePhase_iff (fun x _ => regularFrameAt_of_neat q.val.diagram.neat x)).mp
            q.val.compatiblePhase).1 rfl
      rw [ep, eq]
      exact ⟨1, .one, fun _ _ => one_mul _⟩

    | lifted =>
      obtain ⟨g, cg, ⟨_, cp, sub⟩, e⟩ := d
      obtain ⟨r, hr⟩ := PhaseExtension.exteriorHomotopy p.val.diagram
      let k x := g (r (0, x))
      have ck : ContinuousOn k (PhaseExtension.away p.val.diagram) :=
        cg.comp (fun x hx => ((hr.ct (0, x) hx).comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) (fun x => hr.start x)
      refine ⟨fun t x => Circle.exp (t * k x), ⟨?_, ?_, by simp, ?_⟩, ?_⟩
      · ext x; simp
      · filter_upwards [cp.compl_mem_cocompact,
          (balls_compact p.val.diagram.list).compl_mem_cocompact] with x hx mx t
        have gz : g x = 0 := by_contradiction fun n => hx (sub n)
        simp [k, hr.fixed _ _ (p.val.diagram.balls_closedManifold mx), gz]
      · intro x hx t
        have c : ContinuousAt k x := ck.continuousAt ((PhaseExtension.open_away _).mem_nhds
          (ha.away.symm ▸ (show x ∈ a.val.centersᶜ from hx)))
        exact Circle.exp.continuous.continuousAt.comp (continuousAt_fst.mul
          (c.comp (x := (t, x)) (f := Prod.snd) (g := k) continuousAt_snd))
      intro x hx
      simpa [k, hr.fixed _ _ hx] using e x hx
  have mo := t.motion a.prop.1
  let b : BallGerm.Generator K D := ⟨_, mo.last, D.change a.prop.2 mo.tail_eq⟩
  rw [← he _ _ ha, hf.motion (b := b) mo]
  apply he
  refine ⟨eqb ▸ (show Realizes b.val p.val.diagram from ⟨ha.frame, ha.labeledGerms⟩), ?_⟩

  rw [← eqb]
  intro x hx
  exact (congrArg (r 1 x * ·) (ha.phase hx)).trans (e hx)

omit flat rr hf he in
private lemma reattach (ha : RepresentsGerms a.val p.val) (u : p.val.PhaseEqOnExterior q.val)
    (w : p.val.diagram.w = q.val.diagram.w)
    (g : openings p.val.diagram.list = openings q.val.diagram.list)
    (d : centers (p.val.diagram.list.map toGerm) = centers (q.val.diagram.list.map toGerm)) :
    ∃ b : BallGerm.Generator K D, RepresentsGerms b.val q.val ∧ a.val.field = b.val.field := by
  have w' := w.symm.trans ha.frame
  have t := CompatibleBalls.of_filling q.val.diagram
  rw [w'] at t
  let c : GermDiagram K W := ⟨a.val.field, q.val.diagram.list.map toGerm⟩
  have dc : a.val.centers = c.centers := by rw [GermDiagram.centers,← ha.labeledGerms]; exact d
  have tc : Admissible h D.L c :=
    ⟨t.fits, t.distinctCenters, a.prop.1.bare, fun x hx => a.prop.1.phaseCompatible x (dc.symm ▸ hx)⟩
  refine ⟨⟨c, tc, a.prop.2⟩, ⟨⟨w', rfl⟩, ?_⟩, rfl⟩
  rw [Filling.exterior_openings, ← g]
  exact fun _ hx => (ha.phase hx).trans (u hx)

variable {l r : List (LabeledBall K W)} {i j : LabeledBall K W} {J : FramedLink}
    {g : Bidegree} {kt : InputBall (fillingAmbient W)} {x y : K.Label J g} {α β : ℂ}

omit rr in
lemma swap (u : p.val.PhaseEqOnExterior q.val) (w : p.val.diagram.w = q.val.diagram.w)
    (lp : p.val.diagram.list = l ++ i :: j :: r)
    (lq : q.val.diagram.list = l ++ j :: i :: r) :
    v p = ((-1 : ℂ) ^ (i.lbl.g.1 * j.lbl.g.1)) • v q := by
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨b, hb, e⟩ := reattach ha u w (by
    simp only [lp, lq, openings_append, openings_cons]
    rw [union_left_comm i.opening]) (by
    simp only [lp, lq, List.map_append, List.map_cons, centers_append, centers_cons]
    rw [insert_comm])
  rw [← he _ _ ha, ← he _ _ hb]
  exact hf.swap ⟨e, l.map toGerm, r.map toGerm, toGerm i, toGerm j,
    by simp [← ha.labeledGerms,lp],by simp [← hb.labeledGerms,lq],rfl⟩

omit flat hf he in
private lemma mix_localReplacement (ha : RepresentsGerms a.val p.val)
    (u : p.val.PhaseEqOnExterior q.val)
    (w : p.val.diagram.w = q.val.diagram.w)
    (lp : p.val.diagram.list = relist l r kt x)
    (lq : q.val.diagram.list = relist l r kt y) :
    ∃ b : BallGerm.Generator K D, RepresentsGerms b.val q.val ∧
      LocalReplacement a.val (l.map toGerm) (labeledBall kt y) (r.map toGerm) b.val := by
  obtain ⟨b, hb, e⟩ := reattach ha u w
    (by simp only [lp, lq, relist, openings_append, openings_cons])
    (by simp only [lp, lq, relist, List.map_append, List.map_cons, centers_append, centers_cons]; rfl)

  exact ⟨b, hb, fun _ _ => congrFun e _,[toGerm (labeledBall kt y)], by
    simp [← hb.labeledGerms, lq, relist, labeledBall],
    .reparam _ (rr _ _) (hb.compatibleBalls.cone _ (by simp [lq,relist,labeledBall]))⟩

lemma mix (uq : p.val.PhaseEqOnExterior q.val) (ut : p.val.PhaseEqOnExterior t.val)
    (wq : p.val.diagram.w = q.val.diagram.w) (wt : p.val.diagram.w = t.val.diagram.w)
    (lp : p.val.diagram.list = relist l r kt (α • x + β • y))
    (lq : q.val.diagram.list = relist l r kt x)
    (lt : t.val.diagram.list = relist l r kt y) :
    v p = α • v q + β • v t := by
  obtain ⟨a, ha⟩ := make_generator flat p
  obtain ⟨b, hb, fb⟩ := mix_localReplacement rr ha uq wq lp lq
  obtain ⟨c, hc, fc⟩ := mix_localReplacement rr ha ut wt lp lt
  have ta := ha.compatibleBalls
  have pa := ha.labeledGerms
  rw [lp] at ta pa
  rw [← he _ _ ha, ← he _ _ hb, ← he _ _ hc]
  exact hf.edit ⟨_, _, _, _, _, _, ta.isolatedBall pa, fb, fc⟩

lemma respectsBallRelations : EnhancedSewing.RespectsRelations Subtype.val v where
  isotopy _ _ := moved flat hf he
  phaseEquiv _ _ := invariant_of_phase_homotopy flat hf he
  insert _ _ := plug flat rr hf he
  reparametrize _ _ := reparam flat hf he
  gradedSwap _ _ _ _ _ _ := swap flat hf he
  linearInLabel _ _ _ _ _ _ _ _ _ _ _ _ := mix flat rr hf he

omit he in
lemma exists_respectsBallRelations :
    ∃ v, EnhancedSewing.RespectsRelations Subtype.val v ∧ CompatibleEvaluation f v := by
  obtain ⟨v, h⟩ := exists_germSetoid_grading flat rr hf
  exact ⟨v, respectsBallRelations flat rr hf h, h⟩

end BallEdits

theorem ballRealization : BallRealization where
  realize := admissible_realize
  closed ha r := r.closed ha
  degree := Realizes.degree
  lift_evaluation := Realizes.admissibleSupport_iff
  framingCondition ha r := r.framingCondition ha
  exists_diagram := exists_germDiagram
  respectsBallRelations := BallEdits.exists_respectsBallRelations
  respectsRelations := DescendEvaluation.exists_respectsRelations

end

end OAI.Geometry.Skein.BallGerm
