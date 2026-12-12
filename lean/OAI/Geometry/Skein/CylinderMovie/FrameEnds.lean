import OAI.Geometry.Skein.BallDiagrams
import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
Frame end conditions describe the boundary labels and the closed pictures representing cylinder
movies.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open BallGerm Skein TangleCategory FramedFamily PhasedTangle EnhancedSewing

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {h : PhaseMode}

lemma endFilter_back_iff {p : OpenUnit → Prop} :
    (∀ᶠ t in endFilter, p t) ↔ ∃ d : OpenUnit, ∀ t : OpenUnit, 1 - t.val < d.val → p t :=
  ⟨fun h =>
    let ⟨a, h⟩ := eventually_endFilter.mp h
    ⟨backward a, fun t ht => h _ (show a.val < t.val from (sub_lt_sub_iff_left 1).mp ht)⟩,
   fun ⟨a, h⟩ => eventually_endFilter.mpr ⟨backward a, fun t ht =>
     h t ((sub_lt_comm).mpr ht)⟩⟩

section Frames

abbrev stillFrame (a : Frame (Inner M)) : Frame (Ambient M) := pullFrame (Ambient M) Prod.fst a

structure FrameEnds (a b : Frame (Inner M)) (w : Frame (Ambient M)) : Prop where
  initialSlice : ∀ᶠ t in startFilter, ∀ z, w (z, t) = stillFrame a (z, t)
  finalSlice : ∀ᶠ t in endFilter, ∀ z, w (z, t) = stillFrame b (z, t)
  off : ∀ᶠ z in cocompact _, ∀ t, w (z, t) = stillFrame a (z, t)

private abbrev collarCylinder (M : Manifold.Collars.CollaredPiece 2) :=
  (CollarDomain M).prod openUnitInterval

private abbrev along (M : Manifold.Collars.CollaredPiece 2) :
    (collarCylinder M).X → (Ambient M).X :=
  Prod.map M.body.innerCollar id

private def hasBoundary (p : BoundaryPoints M) (w : Frame (Ambient M)) (u : M.bd.X × OpenUnit)
    (t : OpenUnit) :
    Prop :=
  pullFrame (collarCylinder M) (along M) w (u, t) = pullFrame (collarCylinder M)
    (fun z => z.1.1) p.w (u, t)

variable {p : BoundaryPoints M} {a b : Tangle M p}

private lemma along_localDiffeo (M : Manifold.Collars.CollaredPiece 2) (u) :
    LocalDiffeoAt (collarCylinder M) (Ambient M) (along M) u :=
  (strip_here M u.1).prod (localDiffeoAt_id)

private lemma state_side (a : Tangle M p) :
    ∀ᶠ u in nearBoundary M, ∀ t, hasBoundary p (stillFrame a.w) u t := by
  have aux : ∀ᶠ u in nearBoundary M,
      pullFrame (CollarDomain M) M.body.innerCollar a.w u = pullFrame (CollarDomain M) Prod.fst p.w u := a.collar
  filter_upwards [aux] with u hu t
  rw [hasBoundary, stillFrame, (along_localDiffeo M _).smoothAt.pullFrame_comp smoothAt_fst]
  change pullFrame (collarCylinder M) (M.body.innerCollar ∘ Prod.fst) a.w (u, t) =
    pullFrame (collarCylinder M) (Prod.fst ∘ Prod.fst) p.w (u, t)
  exact (smoothAt_fst.pullFrame_comp (strip_here ..).smoothAt _).symm.trans
    (Eq.trans (by apply pullFrame_mono; exact hu) (smoothAt_fst.pullFrame_comp smoothAt_fst _))

variable {c : TangleCategory.Filling K (interval M.inside)}

private abbrev interiorInclusion (M : Manifold.Collars.CollaredPiece 2) :=
  Prod.map M.interiorInclusion (Subtype.val : OpenUnit → ℝ)

private lemma surfaceMovie_compact_iff :
    IsCompact (closure (interiorInclusion M '' c.exteriorSurface)) ↔
      ∀ᶠ z in atInfinity M, ∀ t, c.w (z, t) = 0 := by
  constructor
  · intro h
    refine (eventually_atInfinity ..).mpr ?_
    have hb :=
      ((balls_compact c.list).image continuous_fst).image M.interiorInclusion_embedding.continuous
    refine ⟨_, (h.image continuous_fst).union hb, fun z hz t => ?_⟩
    by_contra! hs
    have hm : (z, t) ∈ c.exteriorSurface :=
      ⟨fun he => hz (.inr ⟨z, ⟨_, openings_subset he, rfl⟩, rfl⟩), hs⟩
    exact hz (.inl ⟨_, subset_closure ⟨_, hm, rfl⟩, rfl⟩)
  · intro h
    obtain ⟨S, hS, h⟩ := (eventually_atInfinity ..).mp h
    have cp : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := hS.prod isCompact_Icc
    refine cp.of_isClosed_subset isClosed_closure (closure_minimal ?_ cp.isClosed)
    rintro _ ⟨⟨z, t⟩, ⟨_, hs⟩, rfl⟩
    exact ⟨by_contradiction fun hz => hs (h z hz t), t.2.1.le, t.2.2.le⟩

private lemma state_small (a : Tangle M p) : ∀ᶠ z in atInfinity M, ∀ t, stillFrame a.w (z, t) = 0 :=
  (tangle_trivialAtInfinity a).mono fun _ hz _ => (pullFrame_mono (b' := 0) hz).trans rfl

theorem playSurfaceMovie_iff :
    c ∈ Films K a b ↔ IsClosed c.exteriorSurface ∧ FrameEnds a.w b.w c.w := by
  constructor
  · rintro ⟨⟨d, x, y, h⟩, cl, cp⟩
    have side : ∀ᶠ u in nearBoundary M, ∀ t, hasBoundary p c.w u t :=
      ⟨d, fun u hu t => h _ _ _ hu⟩
    refine ⟨cl, ?_, ?_, ?_⟩
    · exact eventually_startFilter.mpr ⟨d, fun t ht z => (x z t ht).trans
        (pullFrame_fst (B := openUnitInterval) a.w (z, t)).symm⟩
    · exact endFilter_back_iff.mpr ⟨d, fun t ht z => (y z t ht).trans
        (pullFrame_fst (B := openUnitInterval) b.w (z, t)).symm⟩
    · refine off_compact M ?_ ?_
      · exact ((surfaceMovie_compact_iff.mp cp).and (state_small a)).mono fun _ h t =>
          (h.1 t).trans (h.2 t).symm
      · exact (side.and (state_side a)).mono fun _ h t =>
          (along_localDiffeo ..).cancel.mp (Eq.trans (h.1 t) (Eq.symm (h.2 t)))
  · rintro ⟨cl, h⟩
    have side : ∀ᶠ u in nearBoundary M, ∀ t, hasBoundary p c.w u t :=
      (((nearBoundary_tends M).eventually h.off).and (state_side a)).mono fun u he t =>
        Eq.trans (by apply pullFrame_mono; exact he.1 t) (he.2 t)
    obtain ⟨d, hd⟩ := eventually_startFilter.mp h.initialSlice
    obtain ⟨e, he⟩ := endFilter_back_iff.mp h.finalSlice
    obtain ⟨f, hf⟩ := side
    refine ⟨⟨min f (min d e), ?_, ?_, ?_⟩, cl, surfaceMovie_compact_iff.mpr ?_⟩
    · exact fun z t ht => (hd t (ht.trans_le
        ((min_le_right ..).trans (min_le_left ..))) z).trans (pullFrame_fst ..)
    · exact fun z t ht => (he t (ht.trans_le (show (min f (min d e)).val ≤ e.val from
        (min_le_right f _).trans (min_le_right d e))) z).trans (pullFrame_fst ..)
    · exact fun u s t hs => hf (u, s) (hs.trans_le (min_le_left ..)) t
    · exact ((h.off.filter_mono (atInfinity_le M)).and (state_small a)).mono fun _ h t =>
        (h.1 t).trans (h.2 t)

end Frames

section Phases

variable {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}

lemma still_phase (x : EnhancedSewing.PhasedTangle s) (z : (Ambient s.piece).X) :
    (still (decoratedTangle x) z).phase = x.phase z.1 := div_one _

lemma small_phase_iff {u : (Ambient M).X → Circle} :
    IsCompact (closure (M.interiorInclusion '' (Prod.fst '' mulSupport u))) ↔
    ∀ᶠ z in atInfinity M, ∀ t, u (z, t) = 1 := by
  rw [eventually_atInfinity]
  constructor
  · intro h
    exact ⟨_, h, fun z hz t => by_contradiction fun hm =>
      hz (subset_closure ⟨z, ⟨(z, t), hm, rfl⟩, rfl⟩)⟩
  · rintro ⟨_, hk, h⟩
    refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
    rintro _ ⟨_, ⟨_, hm, rfl⟩, rfl⟩
    exact by_contradiction fun hn => hm (h _ hn _)

lemma off_small (x : EnhancedSewing.PhasedTangle s) : ∀ᶠ z in atInfinity s.piece, x.phase z = 1 :=
  (decoratedTangle x).trivialAtInfinity.mono fun _ hz => congrArg Fiber.phase hz

lemma off_collar (x : EnhancedSewing.PhasedTangle s) :
    ∀ᶠ z in nearBoundary s.piece, x.phase (s.piece.body.innerCollar z) = s.ends.phase z.1 :=
      x.collar

lemma play_valid (p : PhasedFilm K x y) :
    IsClosed p.diagram.exteriorSurface ∧ (strip (decoratedTangle x) (decoratedTangle y)).ends
      (markOfDiagram p.toPhasedDiagram) := by
  obtain ⟨cl, hf⟩ := playSurfaceMovie_iff.mp p.strip
  obtain ⟨d, hx, hy, h⟩ := p.collar
  refine ⟨cl, ?_, ?_, ?_⟩
  · have ex : ∀ᶠ t in startFilter, t < d := eventually_startFilter.mpr ⟨d, fun _ ht => ht⟩
    exact (hf.initialSlice.and ex).mono fun _ ht z =>
      Fiber.ext (ht.1 z) ((hx z _ ht.2).trans (div_one _).symm)
  · have ex : ∀ᶠ t : OpenUnit in endFilter, 1-t.val < d.val :=
      endFilter_back_iff.mpr ⟨d, fun _ ht => ht⟩
    exact (hf.finalSlice.and ex).mono fun _ ht z =>
      Fiber.ext (ht.1 z) ((hy z _ ht.2).trans (div_one _).symm)
  · have hu : ∀ᶠ z in cocompact _, ∀ t, p.phase (z, t) = x.phase z := by
      have e :
          ∀ᶠ z in nearBoundary s.piece, ∀ t, p.phase (s.piece.body.innerCollar z, t) =
            s.ends.phase z.1 :=
        ⟨d, fun _ hz t => h _ _ _ hz⟩
      exact off_compact _
        (((small_phase_iff.mp p.small).and (off_small x)).mono fun _ h t => (h.1 t).trans h.2.symm)
        ((e.and (off_collar x)).mono fun _ h t => (h.1 t).trans h.2.symm)
    exact (hf.off.and hu).mono fun _ h t =>
      Fiber.ext (h.1 t) ((h.2 t).trans (div_one _).symm)

lemma EndCondition.frame {q : Field (Ambient s.piece)} (h : EndCondition (decoratedTangle x)
      (decoratedTangle y) q) :
    FrameEnds x.tangle.w y.tangle.w q.frame where
  initialSlice := h.initialSlice.mono fun _ ht z => congrArg Fiber.frame (ht z)
  finalSlice := h.finalSlice.mono fun _ ht z => congrArg Fiber.frame (ht z)
  off := h.off.mono fun _ hz t => congrArg Fiber.frame (hz t)

def play_of_valid (p : PhasedDiagram h K (fillingAmbient (CylinderMovie.cylinder s.piece)))
    (cl : IsClosed p.diagram.exteriorSurface) (h : EndCondition (decoratedTangle x)
        (decoratedTangle y) (markOfDiagram p)) : PhasedFilm K x y where
  toPhasedDiagram := p
  strip := playSurfaceMovie_iff.mpr ⟨cl, h.frame⟩
  small := small_phase_iff.mpr <|
    ((h.off.filter_mono (atInfinity_le s.piece)).and (off_small x)).mono fun _ h t =>
      (congrArg Fiber.phase (h.1 t)).trans ((still_phase ..).trans h.2)
  collar := by
    obtain ⟨d, hd⟩ := eventually_startFilter.mp h.initialSlice
    obtain ⟨e, he⟩ := endFilter_back_iff.mp h.finalSlice
    obtain ⟨f, hf⟩ := ((nearBoundary_tends s.piece).eventually h.off).and (off_collar x)
    refine ⟨min f (min d e), ?_, ?_, ?_⟩
    · exact fun z t ht => (congrArg Fiber.phase (hd t (ht.trans_le
        ((min_le_right ..).trans (min_le_left ..))) z)).trans (still_phase ..)
    · exact fun z t ht => (congrArg Fiber.phase (he t (ht.trans_le (show (min f (min d e)).val ≤
              e.val from
        (min_le_right f _).trans (min_le_right d e))) z)).trans (still_phase ..)
    · intro z s t hs
      obtain ⟨h, h'⟩ := hf (z, s) (hs.trans_le (min_le_left ..))
      exact (congrArg Fiber.phase (h t)).trans ((still_phase ..).trans h')

end Phases

def moviePresentation (K : BallOperations) {s : PhasedSite h}
    (x y : EnhancedSewing.PhasedTangle s) :
    DiagramPresentation (strip (decoratedTangle x) (decoratedTangle y))
      (I := PhasedFilm K x y) PhasedFilm.toPhasedDiagram :=
  ⟨rfl, play_valid, fun p => play_of_valid p.val p.property.1 p.property.2, fun _ => rfl,
      fun _ => rfl⟩

end

end OAI.Geometry.Skein.CylinderMovie
