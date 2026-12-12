import OAI.Geometry.Skein.BallDiagrams
import OAI.Geometry.Skein.BallGerm.MovingPoints

/-!
A phase prescribed near the input balls extends to a field representing the labeled germs of a
diagram with closed support.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

open Metric
open scoped unitInterval

variable (b : TangleCategory.Filling K (fillingAmbient W))

namespace PhaseExtension

abbrev away := (centers (b.list.map toGerm))ᶜ

lemma open_away : IsOpen (away b) := finite_centers.isClosed.isOpen_compl

lemma exterior : b.exterior ⊆ away b := compl_subset_compl.mpr (centers_toGerms _)

lemma supp_away : TangleCategory.support b.w ⊆ away b := by
  rintro _ hx ⟨j, hj, rfl⟩
  exact hx ((CompatibleBalls.of_filling b).fits j hj).zero

lemma away_chart {i : LabeledBall K W} (hi : i ∈ b.list) {x} (hx : x ∈ closedDisk 4) :
    i.c x ∈ away b ↔ x ≠ 0 := by
  have h0 : (0 : AmbientSpace) ∈ closedDisk 4 := mem_closedBall_self zero_le_one
  constructor
  · rintro h rfl; exact h ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  · rintro h ⟨_, hm, e⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    change i.c x = j.c 0 at e
    by_cases p : i = j
    · subst j; exact h (i.c.injOn (i.covers hx) (i.covers h0) e)
    exact disjoint_left.mp (b.disjoint hi hj p) ⟨_, hx, rfl⟩ ⟨_, h0, e.symm⟩

lemma regularOnExterior (cl : IsClosed b.exteriorSurface) {x} (hx : x ∈ away b) :
    RegularFrameAt W.toOpenManifold b.w x := by
  by_cases h : x ∈ balls b.list
  · obtain ⟨i, hi, y, hy, rfl⟩ := mem_balls.mp h
    apply ((CompatibleBalls.of_filling b).cone i hi).regularOffCenter ⟨_, hy, rfl⟩
    intro e
    exact hx ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, e⟩
  by_cases s : x ∈ TangleCategory.support b.w
  · exact regularFrameAt_of_neat b.neat x s
  have z : b.w =ᶠ[𝓝 x] 0 := by
    filter_upwards [(balls_compact _).isClosed.isOpen_compl.mem_nhds h,
      cl.isOpen_compl.mem_nhds (fun hx => s hx.2)] with y hy n
    exact not_not.mp (fun m => n ⟨b.balls_closedManifold hy, m⟩)
  exact regularFrameAt_zero.congr z.symm

lemma chart_sup {i : LabeledBall K W} (hi : i ∈ b.list) {x} (hx : x ∈ closedDisk 4) :
    i.c x ∈ TangleCategory.support b.w ↔ x ∈ i.lbl.boundaryLink.cone.support := by
  rw [← (localDiffeoAt_partialDiffeo i.c (i.covers hx)).supp_iff,
      ← i.lbl.boundaryLink.cone.frame_ne]
  exact not_congr (iff_of_eq (congrArg (· = 0) (b.collar i hi x hx).eq_of_nhds))

/-- Strong deformation retraction, directed towards id. -/
structure ExteriorHomotopy (r : I × W.X → W.X) : Prop where
  ct : ∀ z, z.2 ∈ away b → ContinuousAt r z
  start : ∀ x ∈ away b, r (0, x) ∈ b.exterior
  end_eq_id : ∀ x ∈ away b, r (1, x) = x
  stays : ∀ t, ∀ x ∈ away b, r (t, x) ∈ away b

  fixed : ∀ t, ∀ x ∈ b.exterior, r (t, x) = x
  preservesSupport : ∀ t, ∀ x ∈ TangleCategory.support b.w, r (t, x) ∈ TangleCategory.support b.w

private def radialFactor (t : I) (x : AmbientSpace) := max ‖x‖ (1-(t : ℝ)) / ‖x‖

private def radialStretch (t : I) (x : AmbientSpace) := radialFactor t x • x

private lemma radialFactor_pos (t : I) {x : AmbientSpace} (hx : x ≠ 0) : 0 < radialFactor t x :=
  div_pos ((norm_pos_iff.mpr hx).trans_le (le_max_left ..)) (norm_pos_iff.mpr hx)

private lemma radialStretch_ne_zero (t : I) {x : AmbientSpace} (hx : x ≠ 0) :
    radialStretch t x ≠ 0 :=
  smul_ne_zero (radialFactor_pos t hx).ne' hx

private lemma norm_radialStretch (t : I) {x : AmbientSpace} (hx : x ≠ 0) :
    ‖radialStretch t x‖ = max ‖x‖ (1-(t : ℝ)) := by
  rw [radialStretch, norm_smul, Real.norm_of_nonneg (radialFactor_pos t hx).le, radialFactor,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private lemma radialStretch_mapsTo (t : I) {x : AmbientSpace} (hx : x ≠ 0) (h : x ∈ closedDisk 4) :
    radialStretch t x ∈ closedDisk 4 := by
  simpa [closedDisk, norm_radialStretch t hx, t.2.1] using h

private lemma radialStretch_of_norm_ge (t : I) (x : AmbientSpace) (h : 1-(t : ℝ) ≤ ‖x‖) :
    radialStretch t x = x := by
  by_cases hx : x = 0
  · simp [hx, radialStretch]
  simp [radialStretch, radialFactor, max_eq_left h, hx]

theorem exteriorHomotopy : ∃ r, ExteriorHomotopy b r := by
  classical

  have point (t : I) (x : W.X) : ∃ y, (x ∈ b.exterior → y = x) ∧
      (∀ i ∈ b.list, ∀ w ∈ closedDisk 4, i.c w = x → y = i.c (radialStretch t w)) := by
    by_cases hx : x ∈ balls b.list
    · obtain ⟨i, hi, u, hu, rfl⟩ := mem_balls.mp hx
      refine ⟨i.c (radialStretch t u), ?_, ?_⟩
      · intro ex
        have n : u ∉ disk 4 := fun h => b.exterior_avoids hi ex ⟨u, h, rfl⟩
        rw [radialStretch_of_norm_ge _ _ ((sub_le_self _ t.2.1).trans (by simpa [disk] using n))]
      · intro j hj w hw e
        by_cases p : i = j
        · subst j
          rw [i.c.injOn (i.covers hw) (i.covers hu) e]
        exact (disjoint_left.mp (b.disjoint hi hj p) ⟨u, hu, rfl⟩ ⟨w, hw, e⟩).elim
    exact ⟨x, fun _ => rfl,
      fun i hi w hw e => (hx (mem_balls.mpr ⟨i, hi, w, hw, e⟩)).elim⟩
  choose y fix chart using point
  have alt (x) (hx : x ∈ away b) :
      x ∈ b.exterior ∨ ∃ i ∈ b.list, ∃ w ∈ closedDisk 4, w ≠ 0 ∧ i.c w = x := by
    by_cases h : x ∈ balls b.list
    · obtain ⟨i, hi, w, hw, rfl⟩ := mem_balls.mp h
      exact Or.inr ⟨i, hi, w, hw, (away_chart b hi hw).mp hx, rfl⟩
    exact Or.inl (b.balls_closedManifold h)
  refine ⟨uncurry y, ?_, ?_, ?_, ?_, fix, ?_⟩

  · rintro ⟨t, x⟩ hx
    by_cases h : x ∈ balls b.list
    · obtain ⟨i, hi, w, hw, rfl⟩ := mem_balls.mp h
      have nw := (away_chart b hi hw).mp hx
      have it := i.c.map_source (i.covers hw)
      have atw := i.c.left_inv (i.covers hw)
      let c (z : I × W.X) := i.c.symm z.2
      have cc : ContinuousAt c (t, i.c w) :=
        (localDiffeoAt_partialDiffeo i.c.symm it).continuous.comp (f := Prod.snd) (x := (t, i.c w)) continuousAt_snd
      have cw : c (t, i.c w) = w := atw
      have cd : ContinuousAt (fun z => radialStretch z.1 (c z)) (t, i.c w) :=
        ((cc.norm.max (continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt)).div
          cc.norm (by dsimp only; rw [cw]; exact norm_ne_zero_iff.mpr nw)).smul cc
      have ce : ContinuousAt (fun z => i.c (radialStretch z.1 (c z))) (t, i.c w) :=
        ContinuousAt.comp
          (labeledBall_smooth i (cw.symm ▸ radialStretch_mapsTo t nw hw)).continuous cd
      apply ce.congr
      filter_upwards [continuousAt_snd (i.c.open_target.mem_nhds it),
        continuousAt_snd.eventually (b.exterior_eventually_labelledBall hi ⟨w, hw, rfl⟩)]
        with z hz e
      have rt : i.c (c z) = z.2 := i.c.right_inv hz
      by_cases m : c z ∈ closedDisk 4
      · exact (chart _ _ i hi _ m rt).symm
      have n : 1 ≤ ‖c z‖ := le_of_lt (by simpa [closedDisk] using m)

      rw [radialStretch_of_norm_ge _ _ ((sub_le_self _ z.1.2.1).trans n), rt]
      apply (fix z.1 _ _).symm
      apply e.mpr
      rw [← rt]
      exact fun mh => m ((i.c_body (i.c.map_target hz)).mp (i.opening_subset mh))
    apply continuousAt_snd.congr
    filter_upwards [continuousAt_snd ((balls_compact _).isClosed.isOpen_compl.mem_nhds h)]
      with z hz using (fix _ _ (b.balls_closedManifold hz)).symm
  · intro x hx
    rcases alt x hx with ex | ⟨i,hi,w,hw,nw,rfl⟩
    · change y 0 x ∈ _; rw [fix _ _ ex]; exact ex
    change y 0 _ ∈ _
    rw [chart _ _ i hi w hw rfl]
    rw [b.exterior_labelledBall hi ⟨_, radialStretch_mapsTo 0 nw hw, rfl⟩,
        i.c_opening (i.covers (radialStretch_mapsTo 0 nw hw))]
    simp [disk, norm_radialStretch _ nw]
  · intro x hx
    rcases alt x hx with ex | ⟨i,hi,w,hw,nw,rfl⟩
    · exact fix _ _ ex
    exact (chart _ _ i hi w hw rfl).trans (congrArg i.c (radialStretch_of_norm_ge 1 _ (by simp)))
  · intro t x hx
    change y t x ∈ _
    rcases alt x hx with ex | ⟨i,hi,w,hw,nw,rfl⟩
    · rw [fix _ _ ex]; exact hx
    rw [chart _ _ i hi w hw rfl, away_chart b hi (radialStretch_mapsTo t nw hw)]
    exact radialStretch_ne_zero t nw
  · intro t x hx
    change y t x ∈ _
    rcases alt x (supp_away b hx) with ex | ⟨i,hi,w,hw,nw,rfl⟩
    · rw [fix _ _ ex]; exact hx

    rwa [chart _ _ i hi w hw rfl, chart_sup b hi (radialStretch_mapsTo t nw hw),
      FramedLink.mem_cone _ (radialStretch_ne_zero t nw), radialStretch, dir_smul w (radialFactor_pos t nw),
      ← FramedLink.mem_cone _ nw, ← chart_sup b hi hw]

private lemma cont {r} (hr : ExteriorHomotopy b r) {s : Set W.X} (hs : s ⊆ away b) :
    Continuous (fun z : I × s => r (z.1, z.2)) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hr.ct (z.1, z.2) (hs z.2.prop)).comp (x := z) (f := fun z : I × s => (z.1, (z.2 : W.X)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt

lemma skin_htpy :
    Nonempty (ContinuousMap.HomotopyEquiv (TangleCategory.support b.w) b.exteriorSurface) := by
  obtain ⟨r, hr⟩ := exteriorHomotopy b
  let j : C(b.exteriorSurface, TangleCategory.support b.w) :=
    ⟨inclusion (fun _ hx => hx.2), continuous_inclusion _⟩
  let f : C(TangleCategory.support b.w, b.exteriorSurface) :=
    ⟨fun x => ⟨r (0, x), hr.start _ (supp_away b x.prop), hr.preservesSupport _ _ x.prop⟩,
     ((cont b hr (supp_away b)).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have right : f.comp j = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (hr.fixed _ _ x.prop.1)
  refine ⟨f, j, ⟨?_⟩, by rw [right]⟩
  exact {
    toFun := fun z => ⟨r (z.1, z.2), hr.preservesSupport _ _ z.2.prop⟩
    continuous_toFun := (cont b hr (supp_away b)).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (hr.end_eq_id _ (supp_away b x.prop)) }

lemma extend {L : Line W.X} {u} (hL : L.LocallyTrivialOn (away b))
    (hu : L.SectionOn u b.exterior) :
    ∃ v, L.SectionOn v (away b) ∧ EqOn v u b.exterior := by
  classical
  have := locallyCompact W.toOpenManifold
  have := (open_away b).locallyCompactSpace
  obtain ⟨r, hr⟩ := exteriorHomotopy b
  let i := @Subtype.val W.X (· ∈ away b)
  have hl : (L.pull i).LocallyTrivial :=
    hL.pull continuous_subtype_val.continuousOn (fun x _ => x.prop)
  let d (z : I × away b) : away b := ⟨r (z.1, z.2), hr.stays _ _ z.2.prop⟩
  obtain ⟨v, hv, e⟩ := section_deform hl (b.closed_exterior.preimage continuous_subtype_val)
    (hu.pull continuous_subtype_val.continuousOn (fun _ => id))
    d ((cont b hr Subset.rfl).subtype_mk _)
    (fun x => hr.start _ x.prop)
    (fun x => Subtype.ext (hr.end_eq_id _ x.prop))
    (by intro t x hx; change r (t, x) ∈ b.exterior; rw [hr.fixed _ _ hx]; exact hx)
  let g := Function.extend i v u
  have eqn : g ∘ i = v := funext (fun x => Subtype.val_injective.extend_apply _ _ x)
  refine ⟨g, ?_, ?_⟩
  · have : L.SectionOn g (range i) := (Line.pull_has_iff .subtypeVal _ _).mp (by rw [eqn]; exact hv)
    rwa [show range i = _ from Subtype.range_val] at this
  · intro x hx
    exact (congrFun eqn ⟨x, exterior b hx⟩).trans (e hx)

end PhaseExtension

variable {b} {a : GermDiagram K W}

lemma Realizes.away (r : Realizes a b) :
    PhaseExtension.away b = a.centersᶜ := by
  rw [PhaseExtension.away, r.labeledGerms]

lemma Realizes.exterior (r : Realizes a b) :
    b.exterior ⊆ a.centersᶜ :=
  r.away ▸ PhaseExtension.exterior b

lemma Realizes.degree (r : Realizes a b) : a.degree = b.degree := by
  obtain ⟨e⟩ := PhaseExtension.skin_htpy b
  rw [GermDiagram.degree, TangleCategory.Filling.degree, ← r.frame, ← r.labeledGerms, List.map_map, Topology.AlexanderSpanier.Euler.invariant_of_homotopyEquiv e]; rfl

lemma Realizes.admissibleSupport_iff (r : Realizes a b) :
    Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.w) ↔
      Topology.AlexanderSpanier.FiniteCohomology b.exteriorSurface := by
  rw [← r.frame]
  obtain ⟨e⟩ := PhaseExtension.skin_htpy b
  exact ⟨Topology.AlexanderSpanier.Euler.finite_of_homotopy_retract _ _ e.right_inv,
      Topology.AlexanderSpanier.Euler.finite_of_homotopy_retract _ _ e.left_inv⟩

lemma Realizes.closed (r : Realizes a b) (ha : Admissible h L a) : IsClosed b.exteriorSurface := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx
  have he := isClosed_iff_frequently.mp b.closed_exterior x (hx.mono fun _ => And.left)
  refine ⟨he, ?_⟩
  rw [r.frame]
  by_contra n
  exact hx (((ha.phaseCompatible x (r.exterior he)).regularFrame.off n).mono
    (fun _ h hm => h (show _ ∈ TangleCategory.support a.w from r.frame ▸ hm.2)))

lemma Admissible.phase (ha : Admissible h 1 a) (l : h = .lifted) :
    (phaseLine W.toOpenManifold a.w).SectionOn a.u a.centersᶜ := by
  intro x hx
  have h := (ha.phaseCompatible x hx).phased l
  rw [line_one, one_mul] at h
  exact h.mono (subset_univ _)

lemma Realizes.framingCondition (r : Realizes a b) (ha : Admissible h 1 a) :
    CompatiblePhase h b.w b.exterior a.u := by
  rw [compatiblePhase_iff (fun x _ => regularFrameAt_of_neat b.neat x), r.frame]
  exact ⟨ha.bare, fun l => (ha.phase l).mono r.exterior⟩

lemma exists_germDiagram {p : PhasedDiagram h K (fillingAmbient W)}
    (cp : IsClosed p.diagram.exteriorSurface) :
    ∃ a, Admissible h 1 a ∧ RepresentsGerms a p := by
  obtain ⟨hb, hl⟩ :=
    (compatiblePhase_iff (fun x _ => regularFrameAt_of_neat p.diagram.neat x)).mp p.compatiblePhase
  obtain ⟨u, bare, hon, e⟩ : ∃ u : W.X → Circle, (h = .bare → u = 1) ∧
      (h = .lifted → (phaseLine W.toOpenManifold p.diagram.w).SectionOn u (PhaseExtension.away p.diagram)) ∧
      EqOn u p.phase p.diagram.exterior := by
    cases h with
    | bare => exact ⟨1,fun _ => rfl,by simp,fun _ _ => congrFun (hb rfl).symm _⟩
    | lifted =>
      obtain ⟨u, hu, e⟩ := PhaseExtension.extend p.diagram
        (phaseLine_bundleOn (fun _ => PhaseExtension.regularOnExterior p.diagram cp)) (hl rfl)
      exact ⟨u, by simp, fun _ => hu, e⟩

  have h := CompatibleBalls.of_filling p.diagram
  refine ⟨⟨makeField p.diagram.w u, p.diagram.list.map toGerm⟩,
    ⟨h.fits, h.distinctCenters, bare, fun x hx => ⟨PhaseExtension.regularOnExterior p.diagram cp hx,
      fun b => congrFun (bare b) x, fun l => ?_⟩⟩,
    ⟨⟨rfl, rfl⟩, e⟩⟩
  rw [line_one, one_mul]
  exact (hon l _ hx).enlarge (nhdsWithin_le_nhds ((PhaseExtension.open_away p.diagram).mem_nhds hx))

lemma make_ballDiagram (flat : D.L = 1) (a : BallGerm.Generator K D) :
    ∃ p : DiagramFamilyBallDiagram K D, RepresentsGerms a.val p.val := by
  have ha : Admissible h 1 a.val := flat ▸ a.prop.1
  obtain ⟨b, r⟩ := admissible_realize ha
  let p : PhasedDiagram h K (fillingAmbient W) := ⟨b, a.val.u, r.framingCondition ha⟩
  have hp : RepresentsGerms a.val p := ⟨r, fun _ _ => rfl⟩
  exact ⟨⟨p, r.closed ha, D.change a.prop.2 hp.tail⟩, hp⟩

lemma make_generator (flat : D.L = 1) (p : DiagramFamilyBallDiagram K D) :
    ∃ a : BallGerm.Generator K D, RepresentsGerms a.val p.val := by
  obtain ⟨a, ha, h⟩ := exists_germDiagram p.prop.1
  exact ⟨⟨a, flat.symm ▸ ha, D.change p.prop.2 h.tail.symm⟩, h⟩

end

end OAI.Geometry.Skein.BallGerm
