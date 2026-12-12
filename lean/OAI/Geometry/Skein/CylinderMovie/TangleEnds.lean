import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
Frame behavior near the ends of a cylinder characterizes movies of tangles.
-/

/-! `TangleCategory.Filling` criterion by raw frame end behavior. Clear criterion. -/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}

abbrev constantFrame (a : Tangle M p) : Frame (Ambient M) :=
  pullFrame (Ambient M) Prod.fst a.w

lemma constantFrame_eq (a : Tangle M p) (z) :
    constantFrame a z = a.w z.1 ∘L ContinuousLinearMap.fst ℝ _ _ := by
  change _ ∘L derivAt _ _ _ _ = _
  rw [d_fst]

structure TangleEnds (a b : Tangle M p) (w : Frame (Ambient M)) : Prop where
  initialSlice : ∀ᶠ t in startFilter, ∀ z, w (z, t) = constantFrame a (z, t)
  finalSlice : ∀ᶠ t in endFilter, ∀ z, w (z, t) = constantFrame b (z, t)
  off : ∀ᶠ z in cocompact M.inside.X, ∀ t, w (z, t) = constantFrame a (z, t)

lemma endCondition_bare {b : Background .bare M} (x y : DecoratedTangle b) (w : Frame (Ambient M)) :
    EndCondition x y (makeField w 1) ↔ TangleEnds x.tangle y.tangle w := by
  have u (a : DecoratedTangle b) z : (still a z).phase = 1 := by
    change a.phase z.1 / 1 = _
    rw [a.phase_one]
    simp

  constructor
  · intro h
    exact ⟨h.initialSlice.mono (fun _ k z => congrArg Fiber.frame (k z)),
      h.finalSlice.mono (fun _ k z => congrArg Fiber.frame (k z)),
      h.off.mono (fun _ k z => congrArg Fiber.frame (k z))⟩
  intro h
  exact ⟨h.initialSlice.mono (fun _ k z => Fiber.ext (k z) (u _ _).symm),
    h.finalSlice.mono (fun _ k z => Fiber.ext (k z) (u _ _).symm),
    h.off.mono (fun _ k z => Fiber.ext (k z) (u _ _).symm)⟩

variable {a b : Tangle M p} {w : Frame (Ambient M)}

private lemma stays_small (a : Tangle M p) :
    ∀ᶠ z in atInfinity M, ∀ t, constantFrame a (z, t) = 0 :=
  (tangle_trivialAtInfinity a).mono fun z h t => by
    rw [constantFrame_eq]; dsimp only
    rw [h]; rfl

lemma TangleEnds.small (h : TangleEnds a b w) :
    ∀ᶠ z in atInfinity M, ∀ t, w (z, t) = 0 := by
  filter_upwards [h.off.filter_mono (atInfinity_le _), stays_small a] with z hz k t
  exact (hz t).trans (k t)

private abbrev sliceEdge (p : BoundaryPoints M) (w : Frame (Ambient M))
    (z : (CollarDomain M).X) (t : OpenUnit) : Prop :=
  let U := (CollarDomain M).prod openUnitInterval
  pullFrame U (B := Ambient M) (Prod.map M.body.innerCollar id) w (z, t) =
    pullFrame U (B := M.bd) (fun y => y.1.1) p.w (z, t)

private lemma constantFrameSlice (a : Tangle M p) :
    ∀ᶠ z in nearBoundary M, ∀ t, sliceEdge p (constantFrame a) z t := by

  obtain ⟨d, hd⟩ := a.collar
  refine ⟨d, fun z hz t => ?_⟩
  have here := strip_here M z
  have sf := smoothAt_fst (A := CollarDomain M) (B := openUnitInterval) (z := (z, t))
  exact ((((here.prod (localDiffeoAt_id (A := openUnitInterval) (x := t))).smoothAt.pullFrame_comp
          smoothAt_fst a.w).trans
    (sf.pullFrame_comp here.smoothAt a.w).symm).trans
    (pullFrame_mono (hd z hz))).trans (sf.pullFrame_comp smoothAt_fst p.w)

lemma TangleEnds.pinsInInterval (h : TangleEnds a b w) : HasBoundary M a b w := by
  have side : ∀ᶠ z in nearBoundary M, ∀ t, sliceEdge p w z t := by
    filter_upwards [constantFrameSlice a, (nearBoundary_tends M).eventually h.off] with z hz k t
    exact (pullFrame_mono (k t)).trans (hz t)
  obtain ⟨e, he⟩ := side
  obtain ⟨l, hl⟩ := eventually_startFilter.mp h.initialSlice
  obtain ⟨r, hr⟩ := eventually_endFilter.mp h.finalSlice
  refine ⟨min (min l (backward r)) e, ?_, ?_, ?_⟩
  · intro x t ht
    exact (hl _ ((lt_min_iff.mp (lt_min_iff.mp ht).1).1) _).trans (constantFrame_eq ..)
  · intro x t ht
    have j : 1 - t.val < 1 - r.val :=
      lt_of_lt_of_le ht (show (min (min l (backward r)) e) ≤ backward r from
        (min_le_left _ _).trans (min_le_right _ _))
    exact (hr t (show r.val < t.val by linarith) _).trans (constantFrame_eq ..)
  · exact fun x s t hs => he (x, s) ((lt_min_iff.mp hs).2) t

lemma tangleEnds_pinsInInterval (h : HasBoundary M a b w)
    (hs : ∀ᶠ z in atInfinity M, ∀ t, w (z, t) = 0) :
    TangleEnds a b w := by
  obtain ⟨d, l, r, e⟩ := h
  refine ⟨eventually_startFilter.mpr ⟨d, fun t ht x => (l x _ ht).trans
        (constantFrame_eq a (x, t)).symm⟩,
    eventually_endFilter.mpr ⟨backward d, fun t ht x => ?_⟩,
    off_compact M ?_ ?_⟩
  · exact (r x t (sub_lt_comm.mp (show 1 - d.val < t.val from ht))).trans
      (constantFrame_eq b (x, t)).symm
  · filter_upwards [hs, stays_small a] with z hz k t
    exact (hz t).trans (k t).symm
  · have side : ∀ᶠ z in nearBoundary M, ∀ t, sliceEdge p w z t :=
      ⟨d, fun z hz t => e z.1 z.2 t hz⟩
    filter_upwards [side, constantFrameSlice a] with z hz k t
    exact ((strip_here M z).prod (localDiffeoAt_id (A := openUnitInterval) (x := t))).cancel.mp
      ((hz t).trans (k t).symm)

lemma surfaceMovie_iff (s : TangleCategory.Filling K (interval M.inside)) :
    s ∈ Films K a b ↔ IsClosed s.exteriorSurface ∧ TangleEnds a b s.w := by
  constructor
  · rintro ⟨e, c, h⟩
    refine ⟨c, tangleEnds_pinsInInterval e ?_⟩
    have j := (balls_compact s.list).image continuous_fst
    have g : ∀ᶠ z in atInfinity M, ∀ t, (z, t) ∉ balls s.list :=
      ((show ∀ᶠ z in cocompact M.inside.X, ∀ t, (z, t) ∉ balls s.list by
        filter_upwards [j.compl_mem_cocompact] with z hz
        exact fun t m => hz ⟨_, m, rfl⟩)).filter_mono (atInfinity_le M)

    have f : ∀ᶠ z in atInfinity M, ∀ t, (z, t) ∉ s.exteriorSurface :=
      (eventually_atInfinity M _).mpr
        ⟨_, h.image continuous_fst, fun z hz t m =>
          hz ⟨_, subset_closure (mem_image_of_mem _ m), rfl⟩⟩
    filter_upwards [g, f] with z hz k t
    exact by_contradiction fun m => k t ((s.exteriorSurface_closedManifold (hz t)).mpr m)
  · rintro ⟨c, h⟩
    refine ⟨h.pinsInInterval, c, ?_⟩
    obtain ⟨_, j, k⟩ := (eventually_atInfinity _ _).mp h.small
    have u := j.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    refine u.of_isClosed_subset isClosed_closure (closure_minimal ?_ u.isClosed)
    rintro _ ⟨⟨z, t⟩, ⟨-, m⟩, rfl⟩
    exact ⟨by_contradiction (fun hz => m (k z hz t)),
      t.property.1.le, t.property.2.le⟩

abbrev clearFrame (c : UnlabelledFilm K a b) : Frame (Ambient M) := c.val.val.w

lemma clear_ext {c d : UnlabelledFilm K a b} (h : clearFrame c = clearFrame d) : c = d := by
  apply Subtype.ext
  apply Subtype.ext
  obtain ⟨⟨⟨wc, _, l, _, _⟩, _⟩, hc⟩ := c
  obtain ⟨⟨⟨wd, _, r, _, _⟩, _⟩, hd⟩ := d
  change wc = wd at h
  change l = [] at hc
  change r = [] at hd
  subst l r wd; rfl

private lemma no_skin {s : TangleCategory.Filling K (interval M.inside)} (h : s.list = []) :
    s.exteriorSurface = TangleCategory.support s.w := by simp [Filling.exteriorSurface, Filling.exterior, h]

lemma clear_iff (K : BallOperations) (a b : Tangle M p) (w : Frame (Ambient M)) :
    (∃ c : UnlabelledFilm K a b, clearFrame c = w) ↔
      (∀ z, RegularFrameAt (Ambient M) w z) ∧ TangleEnds a b w := by
  constructor
  · rintro ⟨⟨⟨s, h⟩, e⟩, rfl⟩
    obtain ⟨hc, k⟩ := (surfaceMovie_iff _).mp h
    change s.list = [] at e
    rw [no_skin e] at hc
    exact ⟨regularFrameAt_of_closed s.neat hc, k⟩
  · rintro ⟨h, k⟩
    let s : TangleCategory.Filling K (interval M.inside) :=
      Filling.plain _ w (neat_of_regularFrameAt h)
    have hc : IsClosed s.exteriorSurface := by rw [no_skin rfl]; exact closed_of_regularFrameAt h
    exact ⟨⟨⟨s, (surfaceMovie_iff s).mpr ⟨hc, k⟩⟩, rfl⟩, rfl⟩

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {b : Background .bare M}
  {x y : DecoratedTangle b}

def pinlessMovie (c : UnlabelledFilm K x.tangle y.tangle) : Movie K x y :=
  ⟨⟨makeField (clearFrame c) 1,[]⟩, by
    obtain ⟨n, f⟩ := (clear_iff K x.tangle y.tangle (clearFrame c)).mp ⟨c, rfl⟩
    exact ⟨⟨by simp, by simp, fun _ => rfl, fun z _ => ⟨n z, fun _ => rfl, by simp⟩⟩,
      (endCondition_bare x y _).mpr f⟩⟩

lemma bareMovie_ext {a b : Movie K x y} (h : a.val.w = b.val.w)
    (p : a.val.labeledGerms = b.val.labeledGerms) : a = b :=
  Subtype.ext (GermDiagram.ext (Field.ext h ((a.admissible.bare rfl).trans
          (b.admissible.bare rfl).symm)) p)

def pinlessEquiv :
    UnlabelledFilm K x.tangle y.tangle ≃ {m : Movie K x y // m.val.labeledGerms = []} :=
  Equiv.ofBijective (fun c => ⟨pinlessMovie c, rfl⟩)
    ⟨fun _ _ h => clear_ext (congrArg (fun z => z.val.val.w) h), by

      rintro ⟨m, p⟩
      have g : TangleEnds x.tangle y.tangle m.val.w := by
        rw [← endCondition_bare x y]
        rw [show makeField m.val.w 1 = m.val.field from Field.ext rfl (m.admissible.bare rfl).symm]
        exact m.endCondition
      obtain ⟨c, w⟩ := (clear_iff K x.tangle y.tangle m.val.w).mpr ⟨fun z =>
        (m.admissible.phaseCompatible z (by simp [GermDiagram.centers,centers,p])).regularFrame,g⟩
      exact ⟨c, Subtype.ext (bareMovie_ext w p.symm)⟩⟩

lemma clean_onto {m : Movie K x y} (p : m.val.labeledGerms = []) :
    ∃ c, pinlessMovie c = m := by
  obtain ⟨c, e⟩ := pinlessEquiv.surjective ⟨m, p⟩
  exact ⟨c, congrArg Subtype.val e⟩

end

end OAI.Geometry.Skein.CylinderMovie
