import OAI.Geometry.Skein.TangleMovie.LocalEvaluation

/-!
A small ambient isotopy puts a movie into collared intervals suitable for local presentations.
-/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open Projection
open OAI.Topology.AlexanderSpanier (b0)
open TangleMovie.RegularEnds

inductive Subdivided (W : FramedSurface) : ℝ → ℝ → ℝ → ℝ → Prop
| cell {a b l r} (w : RegularBox W a b l r)
    (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
    (thin : AdmitsProjection W a b l r)
    (d : b0 (W.rectangle a b l r) = b0 (W.border a b l r)) :
    Subdivided W a b l r
| splitVertical {a b l r t} (w : RegularBox W a b l r)
    (fst : Subdivided W a t l r)
    (snd : Subdivided W t b l r) :
    Subdivided W a b l r
| stack {a b l r x} (w : RegularBox W a b l r)
    (fst : Subdivided W a b l x)
    (snd : Subdivided W a b x r) :
    Subdivided W a b l r

end

end OAI.Geometry.Skein.SignedDisk

/-! ## Small perturbation -/

namespace OAI.Geometry.Skein.SignedDisk.Subdivision

noncomputable section
open Projection
open TangleMovie
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open TangleMovie.GenericProjection TangleMovie.RegularEnds

set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable {W : FramedSurface} {A : GenericProjection.PerturbationRegion} {ε : ℝ}

/-- Small uniform displacement for all parameters of the isotopy. -/
def SmallIsotopy (f : ℝ→SpaceTime→SpaceTime) (ε : ℝ) : Prop := ∀ u p, dist (f u p) p < ε

lemma SmallIsotopy.inv {f : ℝ→SpaceTime→SpaceTime} (h : SmallIsotopy f ε)
    (r : SupportedIsotopy A f) :
    SmallIsotopy r.invMap ε := by
  intro u p
  obtain ⟨p, rfl⟩ := (r.diffeomorphism u).bijective.2 p
  rw [SupportedIsotopy.invMap, (r.diffeomorphism _).left_inv, dist_comm]
  exact h u p

lemma SmallIsotopy.compose {f g : ℝ→SpaceTime→SpaceTime} (h : SmallIsotopy f (ε/2))
    (j : SmallIsotopy g (ε/2)) :
    SmallIsotopy (fun t => f t ∘ g t) ε := by
  intro u p
  exact (dist_triangle _ (g u p) _).trans_lt
    ((add_lt_add (h _ _) (j _ _)).trans_le (add_halves ε).le)

open Real in
lemma smallIsotopy_glide {Θ E : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : JetPerturbation W A Θ E)
    (j : E→L[ℝ]SpaceTime) (e : 0 < ε) :
    ∀ᶠ θ in 𝓝 0, SmallIsotopy (p.isotopy j θ) ε := by
  obtain ⟨K, k, m⟩ := p.compact_support
  have c : Continuous (fun y : Θ×ℝ×SpaceTime =>
      dist (p.perturb j (y.2.1 • y.1) y.2.2) y.2.2) :=
    (continuous_snd.snd.add (j.continuous.comp (p.smooth.continuous.comp
      ((continuous_snd.fst.smul continuous_fst).prodMk continuous_snd.snd)))).dist
      continuous_snd.snd
  have w : ∀ᶠ θ in 𝓝 0, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, dist (p.perturb j (z.1 • θ) z.2) z.2 < ε :=
    UpperCompactAt.near_uniform (isCompact_Icc.prod k) fun z _ =>
      c.continuousAt.eventually (gt_mem_nhds (by simp [JetPerturbation.perturb, e]))
  refine w.mono fun θ l t x => ?_
  by_cases hx : x ∈ K
  · exact l (smoothTransition t, x)
      ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, hx⟩
  simpa [JetPerturbation.isotopy, JetPerturbation.perturb, m _ hx] using e

open MeasureTheory Module
variable {l₀ r₀ : ℝ}

theorem reachBySmallIsotopy (eps : 0 < ε) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SpaceTime→L[ℝ]E} {C : Set (GenericProjection.SurfaceChart W)} [FiniteDimensional ℝ E]
      {G : AtlasProperty}
    (n : A.positions ⊆ Icc l₀ r₀) (v : RegularEnds.RegularOutside W A)
    (ct : C.Countable) (l : ∀c ∈ C, SurfaceChart.Linear c)
    {j : E→L[ℝ]SpaceTime} (x : LeftInverse L j) (h : AlmostEveryPerturbation A L C G) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      SmallIsotopy f ε ∧ G (r.imageSurface W) (r.pushChart '' C) ∧
       (∀ t y, f t y-y ∈ Set.range j) := by
  obtain ⟨Θ, _, _, _, ⟨p⟩⟩ := exists_jetPerturbation v n E
  let := borel Θ
  let : BorelSpace Θ := ⟨rfl⟩
  let μ : Measure Θ := Measure.addHaar
  have w :
      ∃ᶠ θ in 𝓝 0, ∀r : SupportedIsotopy A (p.isotopy j θ), G (r.imageSurface W)
        (r.pushChart '' C) := by
    intro e
    obtain ⟨U, m, o, y⟩ := mem_nhds_iff.mp e
    exact (o.measure_pos μ ⟨_, y⟩).ne'
      (measure_mono_null m (ae_iff.mp (h.ae p μ x ct l)))
  obtain ⟨θ, q, r, t⟩ :=
    (w.and_eventually ((p.eventually_isotopy j).and (smallIsotopy_glide p j eps))).exists
  exact ⟨_, r, t, q r, fun t y => ⟨_, (add_sub_cancel_left ..).symm⟩⟩

private def firstJetTest : JetTest 1 ℝ TransversePlane TransversePlane where
  points w := ![w]
  condition _ y := ((y 0).2.1, (y 0).2.2.1)

private def secondJetTest :
    JetTest 2 ℝ (TransversePlane×TransversePlane) (TransversePlane×TransversePlane×ℝ) where
  points w := ![w.1, w.2]
  condition _ y := (((y 0).2.1, (y 0).2.2.1),
    ((y 1).2.1, (y 1).2.2.1), (y 0).1-(y 1).1)

variable {C : Set (GenericProjection.SurfaceChart W)}

private lemma timeWeights :
    AlmostEveryPerturbation A dt C (fun _ D => firstJetTest.Transverse A dt D ∧
        secondJetTest.AvoidsZero A dt D) := by
  apply AlmostEveryPerturbation.and
  · apply JetTest.Regular.generic_transverse (t := firstJetTest)
    · refine ⟨by decide, ?_, ?_, ?_⟩
      · intro i;fin_cases i;exact contDiff_id
      · dsimp [firstJetTest, uncurry];fun_prop
      intro _ w
      exact ⟨![(0, w.1, w.2, 0, 0)], fun _ _ => rfl⟩
    · simp
  apply JetTest.Regular.generic_avoidance (t := secondJetTest)
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact contDiff_fst; exact contDiff_snd
    · dsimp [secondJetTest, uncurry];fun_prop
    intro _ w
    refine ⟨![(w.2.2, w.1.1, w.1.2, 0, 0), (0, w.2.1.1, w.2.1.2, 0, 0)], fun r y => ?_⟩
    ext <;> simp [secondJetTest, Matrix.vecHead, Matrix.vecTail];ring
  simp [TransversePlane, finrank_prod]

private lemma test_time
    (h : RegularEnds.RegularOutside W A) (y : ∀p ∈ timeCriticalPoints W A, ∃ c ∈ C,
        SurfaceChart.Contains c p)
    (v : firstJetTest.Transverse A dt C ∧ secondJetTest.AvoidsZero A dt C) :
    MorseTime W A := by
  constructor
  · intro p u
    obtain ⟨c, b, w, e, rfl⟩ := y _ u
    exact ⟨_, _, e, rfl, v.1 ![c] w (valid_single ⟨b, e, h.timeCritical_mem u.1 u.2⟩)
      ((timeCritical_iff_partials c e).mp u.2)⟩

  intro p u q i t
  obtain ⟨c, b, w, e, rfl⟩ := y _ u
  obtain ⟨d, z, r, k, rfl⟩ := y _ i
  exact by_contra fun m => v.2 ![c, d] (w, r)
    (valid_pair ⟨b, e, h.timeCritical_mem u.1 u.2⟩ ⟨z, k, h.timeCritical_mem i.1 i.2⟩ m)
      (Prod.ext ((timeCritical_iff_partials c e).mp u.2)
        (Prod.ext ((timeCritical_iff_partials d k).mp i.2)
          (show c.time w - d.time r = 0 from sub_eq_zero.mpr t)))

private abbrev timeInclusion : ℝ→L[ℝ]SpaceTime := .inl ℝ ℝ Space

theorem existsSmallIsotopy (eps : 0 < ε) (n : A.positions ⊆ Icc l₀ r₀)
    (h : RegularEnds.RegularOutside W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      SmallIsotopy f ε ∧ MorseTime (r.imageSurface W) A := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (movingLocus W A) false (fun _ => h.regularPoint)
    (by intros; contradiction)

  obtain ⟨f, r, t, q, _⟩ :=
    reachBySmallIsotopy eps n h u.countable u.linear (j := Subdivision.timeInclusion)
      (fun _ => rfl) timeWeights
  have y := RegularOutside.regularOutside r.inverse h 1
  refine ⟨_, r, t, test_time y ?_ q⟩
  intro p e
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  obtain ⟨c, w, j⟩ := u.covers p
    ⟨(r.mem_imageSurface _).mp e.1.2, (r.mem_region_iff _ _).mp (y.timeCritical_mem e.1 e.2)⟩
  exact ⟨_, mem_image_of_mem _ w, r.pushChart_contains _ j⟩

open TangleMovie.GenericProjection.Multijet

private abbrev planeShift : TransversePlane→L[ℝ]SpaceTime :=
  .prod 0 (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ) (.prod (.snd ℝ ℝ ℝ) 0))

lemma adjustSmallIsotopy (eps : 0 < ε) (n : A.positions ⊆ Icc l₀ r₀)
    (h : RegularEnds.RegularOutside W A) (z : MorseTime W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f)
      (C : Set (GenericProjection.SurfaceChart (r.imageSurface W))),
      SmallIsotopy f ε ∧ RegularEnds.GenericAtlas A C := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (regularLocus W A) true
    (fun _ e => h.regularPoint e.1) (fun _ e _ => e.2)
  obtain ⟨v⟩ := Atlas.nonempty_atlas W (timeCriticalPoints W A) false
    (fun _ e => RegularSlice.regularPoint (RegularMovie.regularSlab h.movie _ e.1.1) e.1.2) (by intros;contradiction)
  let := z.countable_criticalPoints.to_subtype
  choose c b w a g using fun y : timeCriticalPoints W A => v.covers y y.prop
  let R := (Prod.fst '' timeCriticalPoints W A)ᶜ
  obtain ⟨B, d, o⟩ := TopologicalSpace.exists_countable_dense ↥R
  have ρ : Dense (Subtype.val '' B) :=
    (show DenseRange ((↑) : R→ℝ) from (z.countable_criticalPoints.image Prod.fst).dense_compl ℝ
       |>.mono fun _ y => ⟨⟨_, y⟩, rfl⟩).dense_image continuous_subtype_val o
  let := d.to_subtype
  obtain ⟨f, r, t, ⟨⟨q, i⟩, j, k⟩, s⟩ := reachBySmallIsotopy eps n h (u.countable.union v.countable)
    (fun _ h => h.elim (u.linear _) (v.linear _)) (j := planeShift) (L := planeProjection)
    (fun _ => rfl)

    ((generic_transversality.and generic_avoidance).and
     ((AlmostEveryPerturbation.forall_countable fun t : B => generic_regularTime (t.val : ℝ)).and
      (AlmostEveryPerturbation.forall_countable fun p : timeCriticalPoints W A =>
        (generic_regularTime p.val.1).and (generic_separation (w p) p.val.1))))
  have e (p : SpaceTime) : dt (f 1 p) = dt p :=
    let ⟨_, x⟩ := s 1 p
    sub_eq_zero.mp ((map_sub dt ..).symm.trans (congrArg dt x.symm))

  refine ⟨_, r, _, t, RegularEnds.morseTime r e h z, q, i, RegularOutside.regularOutside r.inverse h
      1, ?_, ?_, ?_⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    have I : p ∈ movingLocus W A :=
      ⟨(r.mem_imageSurface _).mp l.1.1, (r.mem_region_iff _ _).mp l.1.2⟩
    obtain ⟨g, y, n⟩ := u.covers p ⟨I, (r.timeCritical_iff e (h.regularPoint I)).not.mp l.2⟩
    exact ⟨_, mem_image_of_mem _ (Or.inl y), fun _ l => (congrFun (r.chart_time_eq e g) _).trans
      (u.timed_charts _ y rfl _ l), r.pushChart_contains _ n⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    let t : timeCriticalPoints W A := ⟨_, (RegularEnds.mem_criticalPoints_iff r e h _).mp l⟩
    specialize k t
    change RegularTime _ _ p.1 ∧ SeparatedPoint _ _ _ p.1 at k

    rw [show (f 1 p).1 = p.1 from e _]
    exact ⟨k.1, _, mem_image_of_mem _ (Or.inr (b t)), w t, a t, congrArg (f 1) (g t), k.2⟩
  intro t l
  obtain ⟨y, g, m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp l
  obtain ⟨_, ⟨x, y, rfl⟩, u⟩ := ρ.exists_between g
  apply m u
  refine ⟨j ⟨x, y⟩, fun p i η => x.prop ?_⟩
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  exact ⟨_, (RegularEnds.mem_criticalPoints_iff r e h _).mp i, (e _).symm.trans η⟩

theorem small_prepared (n : A.positions ⊆ Icc l₀ r₀) (h : RegularEnds.RegularOutside W A)
    (e : 0 < ε) :
    ∃ (f : ℝ→SpaceTime→SpaceTime), SupportedIsotopy A f ∧ SmallIsotopy f ε ∧
      SeparatedEvents (W.pullback (f 1)) A.a A.b := by
  obtain ⟨_, r, t, z⟩ := existsSmallIsotopy (half_pos e) n h
  obtain ⟨_, s, D, u, v⟩ :=
    adjustSmallIsotopy (half_pos e) n (RegularOutside.regularOutside r.inverse h 1) z
  exact ⟨_, r.inverse.comp s.inverse, (t.inv r).compose (u.inv s),
    r.inverse.pullback_comp s.inverse 1 ▸ v.separatedEvents⟩

end

end OAI.Geometry.Skein.SignedDisk.Subdivision

namespace OAI.Geometry.Skein.SignedDisk.Subdivision

noncomputable section
open Projection
open TangleMovie
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open TangleMovie.GenericProjection TangleMovie.RegularEnds

set_option maxHeartbeats 800000
set_option maxRecDepth 2000

open SignedDisk

variable {W : FramedSurface} {a b l r ε : ℝ}

lemma subdivide_views (v : RegularEnds.Subdivision W a b l r)
    (s : ∀t ∈ Icc a b, ∀x ∈ Icc l r, RegularAt (fun _ : ℝ => W) 0 t x) :
    RegularBox W a b l r ∧ Subdivided W a b l r := by
  induction v with
  | tile e y =>
    have w : RegularBox e.box.W e.box.a e.box.b e.box.l e.box.r :=
      ⟨e.boundary.time_lt, e.boundary.wide, s, e.boundary.west.regularSide, e.boundary.east.regularSide,
        y.regular_ends.1, y.regular_ends.2⟩
    exact ⟨w, .cell w e.measure e.thin y.disks⟩
  | vertical i j ui uj =>
    obtain ⟨_, _, _, p⟩ := exists_evaluation i
    obtain ⟨_, _, _, q⟩ := exists_evaluation j
    obtain ⟨P, z⟩ := ui fun _ m => s _ ⟨m.1, m.2.trans q.tiledMap.lt.le⟩
    obtain ⟨Q, y⟩ := uj fun _ m => s _ ⟨p.tiledMap.lt.le.trans m.1, m.2⟩
    exact ⟨P.regularFamily.vertical Q.regularFamily, .splitVertical
        (P.regularFamily.vertical Q.regularFamily) z y⟩
  | horizontal i j ui uj =>
    obtain ⟨_, _, _, p⟩ := exists_evaluation i
    obtain ⟨_, _, _, q⟩ := exists_evaluation j
    obtain ⟨P, z⟩ := ui fun _ n _ m => s _ n _ ⟨m.1, m.2.trans q.tiledMap.wide.le⟩
    obtain ⟨Q, y⟩ := uj fun _ n _ m => s _ n _ ⟨p.tiledMap.wide.le.trans m.1, m.2⟩
    exact ⟨P.regularFamily.horizontal Q.regularFamily,
        .stack (P.regularFamily.horizontal Q.regularFamily) z y⟩

/-- A picture with possibly several good times and clear seams marked to be fixed pointwise (and
to first order). -/
structure CollaredWindow (W : FramedSurface) (A : GenericProjection.PerturbationRegion) (l r : ℝ) :
    Prop where
  frame : RegularBox W A.a A.b l r
  narrow : A.positions ⊆ Ioo l r
  pure (t : ℝ) (h : t ∈ Icc A.a A.b) (d : t ∉ A.times) : W.genericOn t l r
  seam (x : ℝ) (h : x ∈ Icc l r) (d : x ∉ A.positions) : W.regularSide A.a A.b x

def window (a b l r : ℝ) : GenericProjection.PerturbationRegion :=
  { GenericProjection.PerturbationRegion.unrestricted a b with positions := Ioo l r, isOpen_positions := isOpen_Ioo }

lemma faces {t a b : ℝ} (m : t ∈ Icc a b) (n : t ∉ Ioo a b) : t = a ∨ t = b :=
  or_iff_not_imp_left.mpr fun p => by_contra fun q =>
    n ⟨lt_of_le_of_ne m.1 (Ne.symm p), lt_of_le_of_ne m.2 q⟩

lemma standard_window (w : RegularBox W a b l r) :
    CollaredWindow W (window a b l r) l r where
  frame := w
  narrow := subset_rfl
  pure t h d := by
    obtain rfl|rfl:=faces h d
    exacts [w.regularFamily.bottom, w.regularFamily.top]
  seam x h d := by
    obtain rfl|rfl:=faces h d
    exacts [w.regularFamily.left, w.regularFamily.right]

variable {A : GenericProjection.PerturbationRegion}

lemma side_isotopy {f : ℝ→SpaceTime→SpaceTime} (n : A.positions ⊆ Ioo l r)
    (s : SupportedIsotopy A f) :
    SupportedIsotopy (Equivariant.RegularSides.constraints A.a A.b l r) f :=
  { s with
    fixes_outside := fun t p h => s.fixes_outside t p fun j => h
      ⟨A.times_subset j.1,
        show ¬ (dx p = l ∨ dx p = r) from
          not_or.mpr ⟨(n j.2).1.ne', (n j.2).2.ne⟩⟩ }

lemma extend (v : CollaredWindow W A l r) :
    ∃ Z, RegularEnds.RegularOutside Z A ∧ Extension W Z A.a A.b l r := by
  obtain ⟨δ, d, q⟩ := exists_regular_collar (K := {(0 : ℝ)}) (σ := fun _ => W) isCompact_singleton
    fun p _ => v.frame.constantFamily p
  obtain ⟨g, s⟩ := exists_smoothClip v.frame.regularFamily.width_pos.le d
  have e := (exists_extension_of_collar v.frame.regularFamily (fun x i => q x i 0 rfl) s).2
  refine ⟨_, ⟨e.regular, fun _ i h => e.regular_slice _ i (v.pure _ i h), ?_⟩, e⟩
  intro x y
  by_cases h : x ∈ Icc l r
  · exact e.regular_seam h (v.seam _ h y)
  exact fun t i => pullbackHorizontal.regularFiber s.smooth (q _ (s.mapsTo_collar h) 0 rfl t i).2

theorem relative_subdivide (v : CollaredWindow W A l r) (j : 0 < ε) :
    ∃ f, SupportedIsotopy A f ∧ SmallIsotopy f ε ∧
      Subdivided (W.pullback (f 1)) A.a A.b l r := by
  obtain ⟨_, h, e⟩ := extend v
  obtain ⟨f, s, t, p⟩ := small_prepared (v.narrow.trans Ioo_subset_Icc_self) h j
  have z := RegularOutside.regularOutside s h 1
  have y :=
    RegularEnds.SeparatedEvents.hasTightSubdivision p (RegularMovie.regularSlab z.movie)
      v.frame.regularFamily.width_pos
    (z.regular_seam _ fun m => left_notMem_Ioo (v.narrow m))
    (z.regular_seam _ fun m => right_notMem_Ioo (v.narrow m))
  have u := side_isotopy v.narrow s
  obtain ⟨x, _⟩ := (e.agreeNearBox.symm.pullback u 1).hasTightSubdivision y
  have a : RegularBox (W.pullback (f 1)) A.a A.b l r :=
    (v.frame.pullback u 1).pull (q := (0 : ℝ)) (g := fun _ => 1)
      (Eventually.of_forall fun _ => contDiffAt_const)
  exact ⟨f, s, t, (subdivide_views x a.regularFamily.regularAt).2⟩

theorem subdivide (w : RegularBox W a b l r) (e : 0 < ε) :
    ∃ f, SupportedIsotopy (window a b l r) f ∧ SmallIsotopy f ε ∧
      Subdivided (W.pullback (f 1)) a b l r :=
  relative_subdivide (standard_window w) e

end

end OAI.Geometry.Skein.SignedDisk.Subdivision
