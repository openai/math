import OAI.Geometry.Skein.BallGerm.GermComposition

/-!
A deformation of the circle-valued phase induces a motion of a labeled diagram. The phase can be
kept fixed on prescribed neighborhoods.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

structure PhaseDeformation (h : PhaseMode) (a : GermDiagram K W) (r : ℝ → W.X → Circle) : Prop where
  start : r 0 = 1
  small : ∀ᶠ x in cocompact W.X, ∀ t, r t x = 1
  bare : h = .bare → ∀ t, r t = 1
  cts : ∀ x ∉ a.centers, ∀ t, ContinuousAt (uncurry r) (t, x)

variable {a b : GermDiagram K W} {r g : ℝ → W.X → Circle}

lemma PhaseDeformation.one : PhaseDeformation h a 1 :=
  ⟨rfl, Eventually.of_forall fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => continuousAt_const⟩

lemma PhaseDeformation.exists_modified_phase (hr : PhaseDeformation h a r) {S : Set W.X}
    (hs : IsOpen S) :
    ∃ r' : ℝ → W.X → Circle,
      (∀ t, EqOn (r' t) (r t) Sᶜ) ∧
      ∀ b : GermDiagram K W, a.centers \ S ⊆ b.centers → PhaseDeformation h b r' := by
  let : LocallyCompactSpace W.X :=
    letI : LocallyCompactSpace W.atlas.H :=
      W.atlas.toModel.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    ChartedSpace.locallyCompactSpace W.atlas.H W.X
  have hc : IsCompact (a.centers ∩ S) := (finite_centers.subset inter_subset_left).isCompact
  obtain ⟨f, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isCompact hc hs.isClosed_compl
    (disjoint_left.mpr fun _ h g => g h.2)
  let v (x : W.X) := max (2*f x - 1) 0
  let r' (t : ℝ) (x : W.X) := r (v x * t) x
  refine ⟨r', ?_, ?_⟩
  · intro t x hx
    have : v x = 1 := by unfold v; rw [show f x = 1 from h₁ hx]; norm_num
    unfold r'; rw [this, one_mul]
  intro b hb
  refine ⟨?_, hr.small.mono fun _ h _ => h _, ?_, ?_⟩
  · funext x; unfold r'; rw [mul_zero, hr.start]
  · intro e t; funext x; unfold r'; rw [hr.bare e]
  intro x hx t

  by_cases d : x ∈ a.centers
  · have h : x ∈ S := by_contradiction fun g => hx (hb ⟨d, g⟩)
    have hg : ∀ᶠ y in 𝓝 x, f y < 1/2 :=
      f.continuous.continuousAt (gt_mem_nhds (show f x < 1/2 from
        lt_of_eq_of_lt (show f x = 0 from h₀ ⟨d,h⟩) (by norm_num)))
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually hg] with z hz
    change 1 = r _ _
    rw [show v z.2 = 0 from max_eq_right (by linarith), zero_mul, hr.start]
    rfl
  refine (hr.cts x d (v x * t)).comp (x := (t, x)) (f := fun z : ℝ × W.X => (v z.2 * z.1, z.2)) ?_
  have hv : Continuous v := by unfold v; fun_prop
  exact ((hv.comp continuous_snd).mul continuous_fst |>.prodMk continuous_snd).continuousAt

def changePhase (a : GermDiagram K W) (u : W.X → Circle) : GermDiagram K W :=
  ⟨makeField a.w (u * a.u), a.labeledGerms⟩

lemma changePhase_one (a : GermDiagram K W) : changePhase a 1 = a :=
  GermDiagram.ext (Field.ext rfl (one_mul _)) rfl

variable {L : W.X → LocalPhases}

private lemma continuous_mul_div {X : Type} [TopologicalSpace X] {s : Set X} {x : X}
    (f : X → Circle) {g : X → Circle} (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (g * f / f) s x := by rwa [mul_div_cancel_right]

lemma PhaseDeformation.diagramFamily (hr : PhaseDeformation h a r) (ha : Admissible h L a) :
    DiagramFamily h R univ (fun _ => L) (fun t => changePhase a (r t)) := by
  have m := ha.const (P := R) (s := univ)
  refine DiagramFamily.of (fun _ _ => ha.fits) (fun _ _ => ha.distinctCenters) ?_ ?_ ?_

  · intro e t _ x _
    rw [hr.bare e, changePhase_one, ha.bare e]; rfl
  · intro t ht x hx
    have g := m.phaseCompatible t ht x hx
    refine ⟨g.regularFrame, ?_, ?_⟩
    · intro e
      change (changePhase a (r t)).u x = 1
      rw [hr.bare e, changePhase_one]
      exact g.unphased e
    · intro e
      apply (g.phased e).sectionWithinAt_iff_ratio.mpr
      exact continuous_mul_div (f := a.u ∘ Prod.snd) (hr.cts x hx t).continuousWithinAt
  · obtain ⟨st, d⟩ := m.chartsRepresent
    exact ⟨st, d.labeledGerms, d.coneFamily⟩

structure IsotopyGauge (h : PhaseMode) (L : W.X → LocalPhases) (f : AmbientIsotopy W)
    (g : ℝ → W.X → Circle) :
    Prop where
  start : g 0 = 1
  gaugeCompatible : GaugeOn h (L ∘ Prod.snd) (fun z => L ((f.e z.1).f z.2)) (uncurry g) univ
  small : ∀ᶠ x in cocompact W.X, ∀ t, g t x = 1

variable {f : AmbientIsotopy W}

lemma IsotopyGauge.gaugedPlacementFamily (hg : IsotopyGauge h L f g) :
    GaugedPlacementFamily h R univ (fun _ => L) (fun _ => L) f.e g :=
  ⟨fun _ _ _ => (f.smooth _).smoothGermWithin, hg.gaugeCompatible⟩

private lemma AmbientIsotopy.tail_near (f : AmbientIsotopy W) :
    ∀ᶠ x in cocompact W.X, ∀ t, (f.e t).f =ᶠ[𝓝 x] id := by
  obtain ⟨s, hc, h⟩ := mem_cocompact.mp f.small
  filter_upwards [hc.compl_mem_cocompact] with x hx t
  exact mem_of_superset (hc.isClosed.isOpen_compl.mem_nhds hx) (fun _ hy => h hy t)

def ChangePhaseMatch (a : GermDiagram K W) (c : ℝ → GermDiagram K W)
    (f : AmbientIsotopy W) (g r : ℝ → W.X → Circle) : Prop :=
  ∀ t, gaugePull W.toOpenManifold (f.e t).f (g t) (c t).field = (changePhase a (r t)).field

lemma IsotopyGauge.changePhase (hg : IsotopyGauge h L f g) (ha : Admissible h L a)
    (hr : PhaseDeformation h a r) :
    ∃ c, c 0 = a ∧ FollowsIsotopy h L c f ∧ ChangePhaseMatch a c f g r := by
  choose c hc ho using fun t =>
    exists_placed (f.e t) (g t) [] [] (BallGerm.changePhase a (r t)) a.field
  have m : ChangePhaseMatch a c f g r := fun t => (hc t).field
  have pin (t) : (c t).labeledGerms = a.labeledGerms.map (LabeledGerm.map W (f.e t).f) := by
    simpa only [List.nil_append, List.append_nil, BallGerm.changePhase] using (hc t).labeledGerms
  have e : c 0 = a := by
    apply GermDiagram.ext
    · simpa only [f.start, hg.start, gaugePull_id, hr.start, changePhase_one] using m 0
    · rw [pin, f.start, LabeledGerm.map_id, List.map_id]
  refine ⟨c, e, ?_, m⟩
  constructor

  · exact (hr.diagramFamily ha).map hg.gaugedPlacementFamily (fun t _ => m t)
      (fun t _ => pin t) (fun t _ y hy => (hy (f.onto t y)).elim)
  · rw [e]
    filter_upwards [f.tail_near, hg.small, hr.small] with x hf hg hr t
    have h := congrFun (m t) x
    rw [gaugePull_germ (g' := 1) _ (hf t) (hg t), gaugePull_id] at h
    refine h.trans (Fiber.ext rfl ?_)
    change r t x * a.u x = a.u x
    rw [hr t, one_mul]
  · intro t; rw [e, pin]
  · intro t; rw [e]; exact congrArg Field.frame (m t)

variable {c : ℝ → GermDiagram K W}

lemma FollowsIsotopy.admissible (hc : FollowsIsotopy h L c f) (t : ℝ) : Admissible h L (c t) :=
  hc.diagramFamily.admissible t trivial

lemma FollowsIsotopy.dot (hc : FollowsIsotopy h L c f) (t : ℝ) (x) :
    (f.e t).f x ∈ (c t).centers ↔ x ∈ (c 0).centers := by
  rw [GermDiagram.centers, hc.labeledGerms, centers_map]
  exact (f.e t).inj.mem_set_image

lemma FollowsIsotopy.motion (hc : FollowsIsotopy h L c f) : Motion h L (c 0) (c 1) :=
  Motion.of_all c rfl rfl hc.diagramFamily hc.small

lemma IsotopyGauge.exists_transport (hg : IsotopyGauge h L f g) (ha : Admissible h L a) :
    ∃ c, c 0 = a ∧ FollowsIsotopy h L c f ∧
      ∀ t, gaugePull W.toOpenManifold (f.e t).f (g t) (c t).field = a.field := by
  obtain ⟨c, e, h, m⟩ := hg.changePhase ha PhaseDeformation.one
  exact ⟨c, e, h, fun t => (m t).trans (congrArg GermDiagram.field (changePhase_one a))⟩

private lemma quotient_cts {d : ℝ → GermDiagram K W}
    (hc : FollowsIsotopy .lifted L c f) (hd : FollowsIsotopy .lifted L d f)
    (e : d 0 = c 0) (x) (hx : x ∉ (c 0).centers) (t : ℝ) :
    ContinuousAt (fun z : ℝ × W.X => (c z.1).u ((f.e z.1).f z.2) / (d z.1).u ((f.e z.1).f z.2))
      (t, x) := by
  have ew : (fun t : R.X => (d t).field.frame) = (fun t : R.X => (c t).field.frame) := by
    funext t y
    obtain ⟨x, rfl⟩ := f.onto t y
    apply (place_here (f.e t) x).cancel.mp
    rw [hd.frame, hc.frame, e]
  have gc := hc.diagramFamily.phaseCompatible t trivial _ (mt (hc.dot t x).mp hx)
  have gd := hd.diagramFamily.phaseCompatible t trivial _ (mt (hd.dot t x).mp (e.symm ▸ hx))
  have q := gd.phased rfl
  change (Topology.HermitianLine.Line.SectionWithinAt
    (line (L ∘ Prod.snd) * familyPhaseLine R W.toOpenManifold univ (fun t : R.X => (d t).field.frame))
    _ _ _) at q
  rw [ew] at q
  have r := (gc.phased rfl).continuous q
  have ca : ContinuousAt (fun z : R.X × W.X => (c z.1).u z.2 / (d z.1).u z.2) (t, (f.e t).f x) :=
    (continuousWithinAt_univ ..).mp r
  exact ca.comp (x := (t, x)) (f := fun z : R.X × W.X => (z.1, (f.e z.1).f z.2))
    (continuousAt_fst.prodMk (f.smooth (t, x)).continuous)

lemma IsotopyGauge.phaseDeformation (hg : IsotopyGauge h L f g) (hc : FollowsIsotopy h L c f) :
    ∃ r, PhaseDeformation h (c 0) r ∧ ChangePhaseMatch (c 0) c f g r := by
  obtain ⟨d, e, hd, m⟩ := hg.exists_transport (hc.admissible 0)
  let r (t : ℝ) x := (c t).u ((f.e t).f x) / (d t).u ((f.e t).f x)
  have rb (h' : h = .bare) : r = 1 := by
    funext t x
    unfold r
    rw [(hc.admissible t).bare h', (hd.admissible t).bare h']; exact div_eq_one.mpr rfl
  refine ⟨r, ?_, ?_⟩
  · refine ⟨?_, ?_, fun h' _ => congrFun (rb h') _, ?_⟩
    · funext x; unfold r; rw [e]; exact div_eq_one.mpr rfl
    · filter_upwards [hc.small, hd.small, f.small] with x hc hd hf t
      unfold r; rw [hf t, div_eq_one]
      exact congrArg Fiber.phase ((hc t).trans (by rw [hd t, e]))
    · intro x hx t
      cases h with
      | bare =>
        rw [rb rfl]
        exact continuousAt_const
      | lifted => exact quotient_cts hc hd e x hx t
  · intro t
    refine Field.ext (hc.frame t) (funext fun x => ?_)
    have eq : (d t).u ((f.e t).f x) / g t x = (c 0).u x := congrArg Fiber.phase (congrFun (m t) x)
    change (c t).u ((f.e t).f x) / g t x = r t x * (c 0).u x
    rw [← eq]; unfold r
    exact (div_mul_div_cancel _ _ _).symm

lemma IsotopyGauge.keep (hg : IsotopyGauge h L f g) (hc : FollowsIsotopy h L c f)
    (ha : Admissible h L a)
    {S : Set W.X} (hs : IsOpen S) (dots : (c 0).centers \ S ⊆ a.centers)
    (e : EqOn (c 0).field a.field Sᶜ) :
    ∃ d, d 0 = a ∧ FollowsIsotopy h L d f ∧
      ∀ t, EqOn (c t).field (d t).field ((f.e t).f '' S)ᶜ := by
  obtain ⟨r, hr, m⟩ := hg.phaseDeformation hc
  obtain ⟨r', err, t⟩ := hr.exists_modified_phase hs
  obtain ⟨d, ed, hd, n⟩ := hg.changePhase ha (t a dots)
  refine ⟨d, ed, hd, ?_⟩
  intro t y hy
  obtain ⟨x, rfl⟩ := f.onto t y
  have hx : x ∈ Sᶜ := fun h => hy ⟨_, h, rfl⟩
  rw [← gaugePull_cancel (g := g t) (place_here (f.e t) x).bij.2, m t, n t]
  have ew := congrArg Fiber.frame (e hx)
  refine Fiber.ext ew ?_
  exact congrArg₂ (· * ·) (err t hx).symm (congrArg Fiber.phase (e hx))

lemma IsotopyGauge.move (hg : IsotopyGauge h D.L f g) (a : BallGerm.Generator K D) :
    ∃ b : BallGerm.Generator K D, AmbientMotion h D.L a.val b.val ∧
      Motion h D.L a.val b.val ∧
      gaugePull W.toOpenManifold (f.e 1).f (g 1) b.val.field = a.val.field ∧
      b.val.labeledGerms = a.val.labeledGerms.map (LabeledGerm.map W (f.e 1).f) := by
  obtain ⟨c, e, hc, m⟩ := hg.exists_transport a.prop.1
  have hm : Motion h D.L a.val (c 1) := e ▸ hc.motion
  refine ⟨⟨_, hm.last, D.change a.prop.2 hm.tail_eq⟩,
    ⟨_, _, hc, e, rfl⟩, hm, m 1, ?_⟩
  change (c 1).labeledGerms = _
  rw [← e]
  exact hc.labeledGerms 1

lemma IsotopyGauge.one : IsotopyGauge h 1 f 1 :=
  ⟨rfl, .refl, Eventually.of_forall fun _ _ => rfl⟩

end

end OAI.Geometry.Skein.BallGerm
