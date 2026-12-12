import OAI.Geometry.Skein.BallGerm.BoundaryChange
import OAI.Geometry.Skein.CylinderMovie.EndRestrictions
import OAI.Geometry.Skein.CylinderMovie.MovingSlots

/-!
Matching ends allow movies to be joined by the two half-time embeddings. Reflection and phase
forgetting also act on movies.
-/

/-! Acts through the two half-time embeddings with seam matching. -/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

def lowerPlace (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder M) :=
  ⟨lowerMap M, Manifold.Orientation.positive_of pos_lowerMap,
    fun _ _ h => Prod.ext (by have e := congrArg Prod.fst h; exact e) (lower_mono.injective (congrArg Prod.snd h))⟩

def upperPlace (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder M) :=
  ⟨upperMap M, Manifold.Orientation.positive_of pos_upperMap,
    fun _ _ h => Prod.ext (by have e := congrArg Prod.fst h; exact e) (upper_mono.injective (congrArg Prod.snd h))⟩

def spliceBox (x : DecoratedTangle b) :
    SlotPair (CylinderMovie.cylinder M) (CylinderMovie.cylinder M) (CylinderMovie.cylinder M) where
  L := upperPlace M
  R := lowerPlace M
  disjoint_ranges := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, rfl⟩ ⟨w, e⟩
    exact ((half_before w.2).trans (half_after z.2)).ne (congrArg Prod.snd e)
  g := 1
  h := 1
  field := still x

lemma outside_spliceBox (x : DecoratedTangle b) (q) (t) :
    (q, t) ∉ (spliceBox x).slotRegion ↔ t = midTime := by
  constructor
  · intro h
    rcases tri_mid t with ⟨t,rfl⟩|e|⟨t,rfl⟩
    · exact (h (.inr ⟨(q, t), rfl⟩)).elim
    · exact e
    · exact (h (.inl ⟨(q, t), rfl⟩)).elim
  · rintro rfl (⟨z,h⟩|⟨z,h⟩)
    · exact (half_after z.2).ne (congrArg Prod.snd h.symm)
    · exact (half_before z.2).ne (congrArg Prod.snd h)

lemma Spliced.box {a g c : Picture K M}
    (m : Spliced a y g c) : Overlaid (spliceBox y) a g c := by
  refine ⟨m.upper, m.lower, m.pins, ?_⟩
  rintro ⟨q, t⟩ ht
  obtain rfl := (outside_spliceBox y q t).mp ht
  exact m.seam q

lemma exists_splice (a : Picture K M) (y : DecoratedTangle b) (g : Picture K M) :
    ∃ c, Spliced a y g c :=
  let ⟨c, m⟩ := (spliceBox y).exists a g
  ⟨c,m.last,m.first,fun q => m.off ((outside_spliceBox y q midTime).mpr rfl),m.pins⟩

lemma around_mid {p : OpenUnit → Prop} (hm : p midTime)
    (l : ∀ᶠ t in endFilter, p (lower t)) (r : ∀ᶠ t in startFilter, p (upper t)) :
    ∀ᶠ t in 𝓝 midTime, p t := by
  obtain ⟨a, ha⟩ := eventually_endFilter.mp l
  obtain ⟨b, hb⟩ := eventually_startFilter.mp r
  filter_upwards [lt_mem_nhds (half_before a), gt_mem_nhds (half_after b)] with t hl hr
  rcases tri_mid t with ⟨t,rfl⟩|rfl|⟨t,rfl⟩
  · exact ha t (lower_mono.lt_iff_lt.mp hl)
  · exact hm
  · exact hb t (upper_mono.lt_iff_lt.mp hr)

lemma startFilter_of_lower {p : OpenUnit → Prop} (h : ∀ᶠ t in startFilter, p (lower t)) :
    ∀ᶠ t in startFilter, p t := by
  obtain ⟨a, ha⟩ := eventually_startFilter.mp h
  refine eventually_startFilter.mpr ⟨lower a, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := via_lower (ht.trans (half_before _))
  exact ha t (lower_mono.lt_iff_lt.mp ht)

lemma endFilter_of_upper {p : OpenUnit → Prop} (h : ∀ᶠ t in endFilter, p (upper t)) :
    ∀ᶠ t in endFilter, p t := by
  obtain ⟨a, ha⟩ := eventually_endFilter.mp h
  refine eventually_endFilter.mpr ⟨upper a, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := via_upper ((half_after _).trans ht)
  exact ha t (upper_mono.lt_iff_lt.mp ht)

lemma time_passage {b : P.X → Background h M}
    (e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder M))
      (t : ∀ z, (e.f z).1 = z.1) :
    GaugedPlacementFamily h P s (fun p => ambientWeight (b p)) (fun p => ambientWeight (b p))
      (fun _ => e) (fun _ => 1) where
  smooth p _ z :=
    ((place_here e z).smoothAt.comp (A := P.prod (Ambient M))
      (f := Prod.snd) (x := (p, z)) smoothAt_snd).smoothGermWithin
  gaugeCompatible := by
    simp only [ambientWeight, t]
    exact GaugeOn.refl

section
variable {b : P.X → Background h M} {x y z : ∀ p, DecoratedTangle (b p)}
    {a g c : P.X → Picture K M}

lemma compatibleFamily_still (hx : DecoratedTangleFamilyOn P s x) :
    CompatibleFamily h P (Ambient M) s (fun p => ambientWeight (b p)) (fun p => still (x p)) := by

  have u : DecoratedTangleFamilyOn (P.prod openUnitInterval) (Prod.fst ⁻¹' s) (fun z => x z.1) :=
    hx.reparam ⟨fun _ h => h, fun _ _ => smoothAt_fst.smoothGermWithin⟩
  rw [← show (fun p => sweepField openUnitInterval (fun _ => (x p).field)) = _ from
        funext fun _ => sweepField_const ..]
  exact fun z h => (u.compatible ((z.1, z.2.2), z.2.1) h).sweep h

lemma movieFamily_seam (ha : MovieFamily P s y z a) (hg : MovieFamily P s x y g)
    (m : ∀ p ∈ s, Spliced (a p) (y p) (g p) (c p)) :
    ∀ᶠ t in 𝓝 midTime, ∀ p ∈ s, ∀ q, (c p).field (q, t) = still (y p) (q, t) :=
  around_mid (fun p h => (m p h).seam)
    (hg.finalSlice.mono fun _ h p hp q => ((m p hp).timePullbackL.still_iff ..).mpr (h p hp q))
    (ha.initialSlice.mono fun _ h p hp q => ((m p hp).timePullbackU.still_iff ..).mpr (h p hp q))

lemma MovieFamily.spliced (ha : MovieFamily P s y z a) (hg : MovieFamily P s x y g)
    (m : ∀ p ∈ s, Spliced (a p) (y p) (g p) (c p)) :
    MovieFamily P s x z c where
  start := hg.start
  finish := ha.finish
  regularFamily := by
    refine overlaid_regularFamily (C := fun p => spliceBox (y p))
      (time_passage (upperPlace M) (fun _ => rfl)) (time_passage (lowerPlace M) (fun _ => rfl))
      ha.regularFamily hg.regularFamily (fun p h => (m p h).box) ?_
    rintro p hp ⟨q, t⟩ he
    obtain rfl := (outside_spliceBox (y p) q t).mp he
    refine (compatibleFamily_still ha.start _ hp).congr (area hp) .rfl ?_
    have h : Tendsto (fun z => z.2.2) (fiberNhds s (p, q, midTime)) (𝓝 midTime) :=
      continuous_snd.snd.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin, h.eventually (movieFamily_seam ha hg m)] with z hz eq
    exact (eq z.1 hz z.2.1).symm
  initialSlice := startFilter_of_lower (hg.initialSlice.mono fun _ h p hp q =>
    ((m p hp).timePullbackL.still_iff ..).mpr (h p hp q))
  finalSlice := endFilter_of_upper (ha.finalSlice.mono fun _ h p hp q =>
    ((m p hp).timePullbackU.still_iff ..).mpr (h p hp q))
  off := by
    filter_upwards [hg.off, ha.with_off hg.start, ha.start.agree hg.start] with q l r h p hp t
    rcases tri_mid t with ⟨t,rfl⟩|rfl|⟨t,rfl⟩
    · exact ((m p hp).timePullbackL.still_iff ..).mpr (l p hp t)
    · exact ((m p hp).seam q).trans (gaugePull_mono (h p hp))
    · exact ((m p hp).timePullbackU.still_iff ..).mpr (r p hp t)

end

theorem actual_splice (a : Movie K y z) (g : Movie K x y) :
    ∃! t : Movie K x z, Spliced a.val y g.val t.val := by
  obtain ⟨c, hc⟩ := exists_splice a.val y g.val
  have m := MovieFamily.spliced (P := R) (s := univ)
    (PictureFamily.const a).screen (PictureFamily.const g).screen
    (c := fun _ => c) (fun _ _ => hc)
  exact ⟨m.movie (0 : ℝ) trivial, hc, fun _ h => Subtype.ext (h.raw_unique hc)⟩

variable [HasMovieOperations]

theorem splice_laysL (z : DecoratedTangle b) (g : Movie K x y) :
    InducedByPlacement (upperPlace M) (fun a : Movie K y z => splice a g) :=
  (spliceBox y).laysL g.val _ GaugeOn.refl (fun a => (splice_spec a g).box)

theorem splice_laysR (a : Movie K y z) (x : DecoratedTangle b) :
    InducedByPlacement (lowerPlace M) (fun g : Movie K x y => splice a g) :=
  (spliceBox y).laysR a.val _ GaugeOn.refl (fun g => (splice_spec a g).box)

theorem PictureFamily.splice {b : P.X → Background h M} {x y z : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (y p) (z p)} {g : ∀ p, Movie K (x p) (y p)}
    (ha : PictureFamily P s a) (hg : PictureFamily P s g) :
    PictureFamily P s (fun p => splice (a p) (g p)) :=
  (ha.screen.spliced hg.screen fun _ _ => splice_spec ..).toPictureFamily

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

lemma neg_backward :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation.neg backward :=
  Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.negative_real
          (f := fun t => 1-t) (by fun_prop) fun _ => by simp))

lemma backward_involutive : Involutive backward :=
  fun t => Subtype.ext (show 1-(1-t.val) = t.val by ring)

lemma backward_lt_iff {t u : OpenUnit} : backward t < u ↔ backward u < t := by
  change 1-t.val < u.val ↔ 1-u.val < t.val
  constructor <;> intro h <;> linarith

lemma backward_startFilter : Tendsto backward startFilter endFilter := by
  intro p h
  obtain ⟨a, ha⟩ := eventually_endFilter.mp h
  exact eventually_startFilter.mpr ⟨backward a, fun t ht => ha _
    (by rw [← backward_involutive a,backward_lt_iff,backward_involutive]; exact ht)⟩

lemma backward_endFilter : Tendsto backward endFilter startFilter := by
  intro p h
  obtain ⟨a, ha⟩ := eventually_startFilter.mp h
  exact eventually_endFilter.mpr ⟨backward a, fun t ht => ha _ (backward_lt_iff.mpr ht)⟩

abbrev mirrorMap (M : Manifold.Collars.CollaredPiece 2) := timeMap M backward

abbrev reversal (M : Manifold.Collars.CollaredPiece 2) :=
  gaugePull (Ambient M) (B := Ambient M) (mirrorMap M) 1

lemma mirrorMap_involutive (M : Manifold.Collars.CollaredPiece 2) : Involutive (mirrorMap M) :=
  fun _ => Prod.ext rfl (backward_involutive _)

def mirrorPlace (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
      (CylinderMovie.cylinder M.neg) where
  f := mirrorMap M
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval _)
      (Manifold.Orientation.withOpenInterval M.inside.orientation.neg) _
    rw [Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.withOpenInterval_eq,
        Manifold.Orientation.rightFirst_neg_left, ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod neg_backward
  inj := (mirrorMap_involutive M).injective

lemma mirrorLocalDiffeo (z) : LocalDiffeoAt (Ambient M) (Ambient M) (mirrorMap M) z :=
  place_here (mirrorPlace M) _

lemma reversal_involutive (M : Manifold.Collars.CollaredPiece 2) : Involutive (reversal M) := by
  intro p
  funext z
  rw [reversal, gaugePull_comp_one (mirrorLocalDiffeo z).smoothAt (mirrorLocalDiffeo _).smoothAt,
    show mirrorMap M ∘ mirrorMap M = id from funext (mirrorMap_involutive M), gaugePull_id]

lemma reversal_still (x : DecoratedTangle b) : reversal M (still x) = still x :=
  funext fun z => gaugePull_comp_one (mirrorLocalDiffeo z).smoothAt smoothAt_fst _

lemma reversal_fixes {p : Field (Ambient M)} {q t}
    (h : p (q, backward t) = still x (q, backward t)) :
    reversal M p (q, t) = still x (q, t) :=
  (gaugePull_mono h).trans (congrFun (reversal_still x) _)

lemma EndCondition.off_finish {p} (h : EndCondition x y p) :
    ∀ᶠ q in cocompact M.inside.X, ∀ t, p (q, t) = still y (q, t) := by
  filter_upwards [h.off, x.agree y] with q h e t
  exact (h t).trans (gaugePull_mono e)

lemma EndCondition.reversal {p} (h : EndCondition x y p) :
    EndCondition y x (reversal M p) :=
  ⟨(backward_startFilter.eventually h.finalSlice).mono fun _ h q => reversal_fixes (h q),
    (backward_endFilter.eventually h.initialSlice).mono fun _ h q => reversal_fixes (h q),
    h.off_finish.mono fun _ h _ => reversal_fixes (h _)⟩

lemma boundaryEquiv_mirrorPlace (x y : DecoratedTangle b) :
    BoundaryEquiv (strip x y) (strip y.opposite x.opposite) (mirrorPlace M) 1 where
  onto := (mirrorMap_involutive M).surjective
  gaugeCompatible := GaugeOn.refl
  ends p := by
    change EndCondition y.opposite x.opposite p ↔ EndCondition x y (reversal M p)
    refine ⟨fun h => EndCondition.reversal ⟨h.initialSlice, h.finalSlice, h.off⟩, fun h => ?_⟩
    have e := h.reversal
    rw [reversal_involutive M p] at e
    exact ⟨e.initialSlice, e.finalSlice, e.off⟩

lemma whole_mirror (a : Picture K M) : PlacementOnly (mirrorPlace M) 1 a (reflectedPicture a) :=
  ⟨reversal_involutive M _, (List.append_nil _).symm⟩

lemma mirror_passage (b : P.X → Background h M) :
    GaugedPlacementFamily h P s (fun p => ambientWeight (b p)) (fun p => ambientWeight
        (b p).opposite)
      (fun _ => mirrorPlace M) (fun _ => 1) :=
  ⟨fun p _ z =>
    ((mirrorLocalDiffeo z).smoothAt.comp (A := P.prod (Ambient M))
      (f := Prod.snd) (x := (p, z)) smoothAt_snd).smoothGermWithin, GaugeOn.refl⟩

lemma MovieFamily.mirror {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : P.X → Picture K M} (ha : MovieFamily P s x y a) :
    MovieFamily P s (fun p => (y p).opposite) (fun p => (x p).opposite)
      (fun p => reflectedPicture (a p)) where
  start := ha.finish.opposite
  finish := ha.start.opposite
  regularFamily := ha.regularFamily.map (mirror_passage b) (fun _ _ => (whole_mirror _).field)
    (fun _ _ => rfl) (fun _ _ z hz => (hz ((mirrorMap_involutive M).surjective z)).elim)
  initialSlice := (backward_startFilter.eventually ha.finalSlice).mono fun _ h p hp q =>
    reversal_fixes (h p hp q)
  finalSlice := (backward_endFilter.eventually ha.initialSlice).mono fun _ h p hp q =>
    reversal_fixes (h p hp q)
  off := (ha.with_off ha.finish).mono fun _ h p hp _ =>
    reversal_fixes (h p hp _)

theorem actual_mirror (a : Movie K x y) :
    ∃ t : Movie K y.opposite x.opposite, t.val = reflectedPicture a.val :=
  ⟨((PictureFamily.const (P := R) (s := univ) a).screen.mirror).movie (0 : ℝ) trivial, rfl⟩

abbrev reflectionEquiv (K : BallOperations) (x y : DecoratedTangle b) :
    CylinderMovie.SkeinModule K x y ≃ₗ[ℂ] CylinderMovie.SkeinModule K y.opposite x.opposite :=
  (boundaryEquiv_mirrorPlace x y).skeinModule

section
variable [HasMovieOperations]

lemma reflectionEquiv_classOf (a : Movie K x y) :
    reflectionEquiv K x y (classOf a) = classOf (mirror a) :=
  (boundaryEquiv_mirrorPlace x y).skeinModule_placementOnly a (mirror a) (whole_mirror _)

lemma degree_mirror (a : Movie K x y) : CylinderMovie.degree (mirror a) = CylinderMovie.degree a :=
  congrArg (· + boundaryShift b)
    ((whole_mirror _).framePlacement.placementOnly_degree (boundaryEquiv_mirrorPlace x y).onto).symm

lemma PictureFamily.mirror {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)} (ha : PictureFamily P s a) :
    PictureFamily P s (fun p => mirror (a p)) :=
  ha.screen.mirror.toPictureFamily

end

section
variable {A : OpenManifold k} {B : OpenManifold l}

def forgetPhaseAt (i : Fiber A) : Fiber A := ⟨i.frame, 1⟩

abbrev forgetPhase (a : Field A) : Field A := forgetPhaseAt ∘ a

lemma look_forgetPhase (f : A.X → B.X) (g : A.X → Circle) (p : Field B) :
    gaugePull A f 1 (forgetPhase p) = forgetPhase (gaugePull A f g p) :=
  funext fun _ => Fiber.ext rfl (div_one (1 : Circle))

end

section
variable {W : Manifold.Collars.OrientedManifold 4} {L : W.X → LocalPhases} {a b c : GermDiagram K W}

lemma admissible_forgetPhase (ha : Admissible h L a) : Admissible .bare 1 (forgetPhasePic a) :=
  ⟨ha.fits, ha.distinctCenters, fun _ => rfl, fun x hx => ⟨(ha.phaseCompatible x hx).regularFrame,
        fun _ => rfl, nofun⟩⟩

lemma regularFamily_forgetPhase {L : P.X → W.X → LocalPhases} {a : P.X → GermDiagram K W}
    (ha : DiagramFamily h P s L a) : DiagramFamily .bare P s 1 (fun p => forgetPhasePic (a p)) :=
  let ⟨_, hz⟩ := ha.chartsRepresent
  ⟨fun p hp => admissible_forgetPhase (ha.admissible p hp),
    fun p hp x hx => ⟨(ha.phaseCompatible p hp x hx).regularFrame, fun _ => rfl, nofun⟩,
    _, hz.labeledGerms, hz.coneFamily⟩

lemma motion_forgetPhase (m : Motion h L a b) :
    Motion .bare 1 (forgetPhasePic a) (forgetPhasePic b) := by
  obtain ⟨_, rfl, rfl, m, sm⟩ := m
  exact ⟨_, rfl, rfl, regularFamily_forgetPhase m, sm.mono fun _ e p hp => congrArg forgetPhaseAt
      (e p hp)⟩

lemma swap_forgetPhase {sign} (m : Swap a sign b) :
    Swap (forgetPhasePic a) sign (forgetPhasePic b) :=
  ⟨congrArg forgetPhase m.1, m.2⟩

lemma edit_forgetPhase {kt α β} (m : Edit a kt α β b c) :
    Edit (forgetPhasePic a) kt α β (forgetPhasePic b) (forgetPhasePic c) :=
  let ⟨l, r, i, g, x, y, p, q, t⟩ := m
  ⟨l, r, i, g, x, y,
    ⟨p.labeledGerms, p.disjointCenters, p.cone⟩,
    ⟨fun _ h => congrArg forgetPhaseAt (q.1 h), q.2⟩,
    ⟨fun _ h => congrArg forgetPhaseAt (t.1 h), t.2⟩⟩

end

lemma still_forget (x : DecoratedTangle b) : still x.forget = forgetPhase (still x) :=
  look_forgetPhase (A := Ambient M) Prod.fst 1 x.field

lemma EndCondition.forgetPhase {a : Field (Ambient M)} (ha : EndCondition x y a) :
    EndCondition x.forget y.forget (forgetPhase a) :=
  ⟨ha.initialSlice.mono fun _ h q => by rw [still_forget]; exact congrArg forgetPhaseAt (h q),
    ha.finalSlice.mono fun _ h q => by rw [still_forget]; exact congrArg forgetPhaseAt (h q),
    ha.off.mono fun _ h t => by rw [still_forget]; exact congrArg forgetPhaseAt (h t)⟩

theorem actual_forgetPhaseMovie (a : Movie K x y) :
    ∃ t : Movie K x.forget y.forget, t.val = forgetPhasePic a.val :=
  ⟨⟨_, admissible_forgetPhase a.admissible, EndCondition.forgetPhase a.endCondition⟩, rfl⟩

/-- Existence for all the fundamental movie operations. -/
theorem hasMovieOperations : HasMovieOperations where
  idle K _ _ _ x := actual_idle K x
  compose := actual_splice
  trace K _ _ _ _ _ j h := actual_trace K j h
  placeAlong r h _ _ a := actual_placeAlong r h a
  placeUnary F _ _ a := actual_placeUnary F a
  pair F _ _ _ _ a b := actual_pair F a b
  mirror := actual_mirror
  forgetPhaseMovie := actual_forgetPhaseMovie

variable [HasMovieOperations]

lemma degree_forgetPhaseMovie (a : Movie K x y) :
    CylinderMovie.degree (forgetPhaseMovie a) = CylinderMovie.degree a := rfl

lemma respectsRelations_forgetPhaseMovie {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {f : Movie K x.forget y.forget → Z} (hf : RespectsRelations f) :
    RespectsRelations (fun a : Movie K x y => f (forgetPhaseMovie a)) :=
  ⟨⟨fun hm => hf.motion (motion_forgetPhase hm), fun hs => hf.swap (swap_forgetPhase hs)⟩,
    fun he => hf.edit (edit_forgetPhase he)⟩

def forgetMap (K : BallOperations) (x y : DecoratedTangle b) :
    CylinderMovie.SkeinModule K x y →ₗ[ℂ] CylinderMovie.SkeinModule K x.forget y.forget :=
  (respectsRelations_forgetPhaseMovie classOf_respectsRelations).lift

lemma forgetMap_classOf (a : Movie K x y) :
    forgetMap K x y (classOf a) = classOf (forgetPhaseMovie a) :=
  (respectsRelations_forgetPhaseMovie classOf_respectsRelations).lift_classOf a

end

end OAI.Geometry.Skein.CylinderMovie
