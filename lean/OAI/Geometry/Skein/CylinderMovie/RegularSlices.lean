import OAI.Geometry.Manifold.TransverseHeight
import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.PhasedTangle.Components

/-!
Regular time slices recover spatial fields from a movie and identify its initial and final ends.
-/

/-! Regular slices of movies. -/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}
variable {x y : DecoratedTangle b}

abbrev timeCoord {M : Manifold.Collars.CollaredPiece 2} (z : (CylinderMovie.cylinder M).X) :=
    z.2.val

abbrev sliceInclusion (t : OpenUnit) (q : M.inside.X) : (CylinderMovie.cylinder M).X := (q, t)

abbrev TransverseAt (p : Field (Ambient M)) (z : (CylinderMovie.cylinder M).X) :=
  z ∈ TangleCategory.support p.frame → Surjective ((slice z.2 p z.1).frame)

structure RegularAt (a : Picture K M) (z : (CylinderMovie.cylinder M).X) : Prop where
  avoid : z ∉ a.centers
  lit : TransverseAt a.field z

def Regular (a : Picture K M) (t : OpenUnit) :=
  ∀ x, CylinderMovie.RegularAt a (x, t)

lemma smooth_sliceInclusion {t : OpenUnit} {q : M.inside.X} :
    SmoothAt (Inner M) (Ambient M) (sliceInclusion t) q :=
  smoothAt_id.pair (smoothAt_const _)

lemma still_slice (x : DecoratedTangle b) (t : OpenUnit) :
    slice t (still x) = x.field := by
  funext q
  rw [slice, still, gaugePull_comp_one smooth_sliceInclusion smoothAt_fst]
  exact congrFun (gaugePull_id x.field) q

lemma lit_of_still {p : Field (Ambient M)} {x : DecoratedTangle b} {z}
    (h : p z = still x z) : TransverseAt p z := by
  intro hz
  have hp : slice z.2 p z.1 = x.field z.1 :=
    (gaugePull_mono h).trans (congrFun (still_slice x z.2) z.1)
  have hx : z.1 ∈ TangleCategory.support x.field.frame := by
    intro hx
    apply hz
    rw [Field.frame, h]
    exact ContinuousLinearMap.ext (fun _ => DFunLike.congr_fun hx _)
  rw [hp]
  exact (x.compatible _).regularFrame.surjective hx

lemma pos_localDiffeo (t : OpenUnit) : LocalDiffeoAt openUnitInterval R Subtype.val t :=
  Manifold.Orientation.positive_pos_val.regular _

lemma smooth_height {z : (CylinderMovie.cylinder M).X} : SmoothAt (Ambient M) R timeCoord z :=
  (pos_localDiffeo z.2).smoothAt.comp smoothAt_snd

lemma d_height (z : (CylinderMovie.cylinder M).X) :
    derivAt (Ambient M) R timeCoord z = ContinuousLinearMap.snd ℝ _ _ := by
  have h : derivAt openUnitInterval R Subtype.val z.2 = .id ℝ ℝ := Orientation.mfderiv_pos _
  change derivAt ((Inner M).prod openUnitInterval) R (Subtype.val ∘ Prod.snd) z = _
  rw [(pos_localDiffeo z.2).smoothAt.d_comp smoothAt_snd, h, d_snd]; rfl

lemma d_sliceInclusion (t : OpenUnit) (q : M.inside.X) (v) :
    derivAt (Inner M) (Ambient M) (sliceInclusion t) q v = (v, 0) := by
  change derivAt (Inner M) ((Inner M).prod openUnitInterval) (fun q => (id q, t)) q v = _
  rw [smoothAt_id.d_pair (smoothAt_const (B := openUnitInterval) (A := Inner M) t), d_id, d_const]; rfl

lemma slice_w (p : Field (Ambient M)) (t) (q) (v) :
    (slice t p q).frame v = (p (q,t)).frame (v,0) := by rw [← d_sliceInclusion t q]; rfl

lemma lit_iff_clear {p : Field (Ambient M)} {z : (CylinderMovie.cylinder M).X}
    (hn : RegularFrameAt (Ambient M) p.frame z) :
    TransverseAt p z ↔ Manifold.TransverseHeight.TransverseAt (Ambient M) p.frame timeCoord z := by
  obtain ⟨q, t⟩ := z
  constructor
  · intro h hz
    obtain ⟨u, hu⟩ := h hz (- (p (q, t)).frame (0, (1 : ℝ)))
    rw [slice_w] at hu

    let v := ((u, 0) : ((Inner M).atlas.E × ℝ))
    refine ⟨v+(0, (1 : ℝ)), ?_, ?_⟩
    · change (p _).frame ((u, 0)+(0, (1 : ℝ))) = _
      rw [map_add, hu, neg_add_cancel]
    · rw [d_height]
      exact zero_add _
  · intro h hz w
    obtain ⟨⟨v, r⟩, hv⟩ :=
      (Manifold.TransverseHeight.regularOnKernel_iff_surjective (hn.surjective hz)).mp (h hz) (w, 0)
    rw [d_height] at hv
    obtain rfl : r = 0 := congrArg Prod.snd hv
    exact ⟨v, (slice_w ..).trans (congrArg Prod.fst hv)⟩

lemma finite_dots (a : Picture K M) : a.centers.Finite := by
  classical
  exact (a.labeledGerms.toFinset.finite_toSet.image LabeledGerm.center).subset
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩)

theorem dense_regular (a : Movie K x y) : Dense {t | Regular a.val t} := by
  let : SecondCountableTopology (Ambient M).X := (CylinderMovie.cylinder M).secondCountable
  have h := Manifold.TransverseHeight.dense_regularValues (n := 2) (Ambient M) a.val.w timeCoord
    ((finite_dots a.val).image timeCoord).countable le_rfl
  refine (h.preimage (f := (Subtype.val : OpenUnit → ℝ))
    isOpen_Ioo.isOpenMap_subtype_val).mono ?_
  intro t ht q
  have he : (q, t) ∉ a.val.centers := fun e => ht.1 ⟨_, e, rfl⟩
  have hn := (a.admissible.phaseCompatible (q, t) he).regularFrame
  exact ⟨he, (lit_iff_clear hn).mpr (fun hz => ht.2 _ hz rfl hn smooth_height)⟩

def regularSlice (a : Movie K x y) {t : OpenUnit} (ht : CylinderMovie.Regular a.val t) :
    DecoratedTangle b :=
  realizeNear (a := slice t a.val.field)
    (fun q => (a.admissible.phaseCompatible (q, t) (ht q).avoid).pull
        (W := univ) smooth_sliceInclusion
      (.of_forall fun _ => trivial) .refl (ht q).lit)
    x (a.endCondition.off.mono fun q h =>
      (gaugePull_mono (h t)).trans (congrFun (still_slice x t) q))

theorem regularSlice_field (a : Movie K x y) {t : OpenUnit} (ht : CylinderMovie.Regular a.val t) :
    (regularSlice a ht).field = slice t a.val.field := rfl

section
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)}

theorem PictureFamily.regularSlice_wide (ha : PictureFamily P s a)
    {t : P.X → OpenUnit} (ht : ∀ p ∈ s, SmoothGermWithin P openUnitInterval t s p)
    (hg : ∀ p ∈ s, CylinderMovie.Regular (a p).val (t p))
    {g : ∀ p, DecoratedTangle (b p)} (he : ∀ p, ∀ hp : p ∈ s, regularSlice (a p) (hg p hp) = g p) :
    DecoratedTangleFamilyOn P s g := by
  apply ha.start.of_near
  · filter_upwards [ha.off] with q h p hp
    rw [← he p hp]
    exact (gaugePull_mono (h p hp (t p))).trans (congrFun (still_slice (x p) (t p)) q)
  · intro z hz
    let f (y : P.X × M.inside.X) := sliceInclusion (t y.1) y.2
    have hf : SmoothGermWithin (P.prod (Inner M)) (Ambient M) f (Prod.fst ⁻¹' s) z :=
      smoothAt_snd.smoothGermWithin.pair ((ht _ hz).comp smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin)

    have hy := hg _ hz z.2
    refine ((ha.regularFamily.phaseCompatible _ hz (f z) hy.avoid).pull
      (L := fun p => (b p).phases) (area hz) hf self_mem_nhdsWithin .refl hy.lit).congr
      (area hz) (.refl ..) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg (fun x => x.field w.2) (he w.1 hw)

end

theorem stud_tip {W : Manifold.Collars.OrientedManifold 4} {i : ChartFamily K P W} {w}
    (hi : ConeFamily s i w) : ContinuousOn (fun p => i.center p) s :=
  fun p hp =>
    ((hi.smooth p hp).continuous hp).comp (f := fun p => (p, 0)) (s := s)
      (continuousWithinAt_id.prodMk continuousWithinAt_const)
      (fun _ => id)

section
variable {W : Manifold.Collars.OrientedManifold 4} {L : P.X → W.X → LocalPhases}
  {a : P.X → GermDiagram K W}

theorem dot_graph (ha : DiagramFamily h P s L a) (hs : IsCompact s) :
    IsCompact {z : P.X × W.X | z.1 ∈ s ∧ z.2 ∈ (a z.1).centers} := by
  classical
  obtain ⟨l, hl⟩ := ha.chartsRepresent
  let f (i : ChartFamily K P W) p := (p, i.center p)
  rw [show {z | _} = ⋃ i ∈ (l.toFinset : Set (ChartFamily K P W)), f i '' s from ?_]
  · exact l.toFinset.finite_toSet.isCompact_biUnion fun i hi =>
      hs.image_of_continuousOn (continuousOn_id.prodMk
        (stud_tip (hl.coneFamily _ (List.mem_toFinset.mp hi))))
  ext ⟨p, x⟩
  constructor
  · rintro ⟨hp, i, hi, rfl⟩
    rw [hl.labeledGerms p hp] at hi
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hi
    exact mem_iUnion₂.mpr ⟨i, List.mem_toFinset.mpr hi', p, hp, rfl⟩
  · intro he
    obtain ⟨i, hi, q, hq, e⟩ := mem_iUnion₂.mp he
    rw [← e]
    refine ⟨hq, i.labeledGerm q, ?_, rfl⟩
    change _ ∈ (a q).labeledGerms
    rw [hl.labeledGerms q hq]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hi)

end

def singularLocus (s : Set P.X) (a : P.X → Picture K M) :=
  {z : P.X × (CylinderMovie.cylinder M).X | z.1 ∈ s ∧ ¬ CylinderMovie.RegularAt (a z.1) z.2}

section
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)}

theorem PictureFamily.normal_out (ha : PictureFamily P s a) :
    ∀ᶠ z in cocompact ((CylinderMovie.cylinder M).X), ∀ p ∈ s, TransverseAt (a p).val.field z := by
  apply three_ends.mpr
  exact ⟨ha.initialSlice.mono (fun _ h q p hp => lit_of_still (h p hp q)),
    ha.finalSlice.mono (fun _ h q p hp => lit_of_still (h p hp q)),
    ha.off.mono (fun _ h t p hp => lit_of_still (h p hp t))⟩

variable [T2Space P.X]

theorem PictureFamily.singularLocus_compact (ha : PictureFamily P s a) (hs : IsCompact s) :
    IsCompact (singularLocus (P := P) s (fun p => (a p).val)) := by
  have kd := dot_graph ha.regularFamily hs
  obtain ⟨L, hL, h⟩ := mem_cocompact.mp ha.normal_out
  refine (kd.union (hs.prod hL)).of_isClosed_subset ?_ ?_
  swap
  · rintro ⟨p, z⟩ ⟨hp, hz⟩
    by_cases he : z ∈ (a p).val.centers
    · exact Or.inl ⟨hp, he⟩
    · exact Or.inr ⟨hp, by_contradiction fun hl => hz ⟨he, h hl p hp⟩⟩

  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, z⟩ hz
  by_cases hp : p ∈ s
  swap
  · exact mem_of_superset ((hs.isClosed.preimage continuous_fst).isOpen_compl.mem_nhds hp)
      (fun _ hx h => hx h.1)
  have hg : CylinderMovie.RegularAt (a p).val z := by_contradiction fun he => hz ⟨hp, he⟩
  have hc :=
    Manifold.TransverseHeight.transverseAt_eventually hp
      (ha.regularFamily.phaseCompatible p hp z hg.avoid).regularFrame
    (smooth_height.comp smoothAt_snd).smoothGermWithin
    ((lit_iff_clear ((a p).admissible.phaseCompatible z hg.avoid).regularFrame).mp hg.lit)
  let : T2Space (CylinderMovie.cylinder M).X := (CylinderMovie.cylinder M).hausdorff
  have hn := kd.isClosed.isOpen_compl.mem_nhds (x := (p, z)) (fun h => hg.avoid h.2)
  filter_upwards [hn, eventually_nhdsWithin_iff.mp hc] with y hn hc
  rintro ⟨hy, hy'⟩
  have he : y.2 ∉ (a y.1).val.centers := fun e => hn ⟨hy, e⟩
  exact hy' ⟨he, (lit_iff_clear ((a _).admissible.phaseCompatible _ he).regularFrame).mpr (hc hy)⟩

/-- All events near a time fit into prescribed neighborhoods. -/
theorem PictureFamily.watch (ha : PictureFamily P s a) (hs : IsCompact s)
    {p : P.X} {t : OpenUnit} {U : Set M.inside.X}
    (ho : IsOpen U) (hu : ∀ q, ¬ CylinderMovie.RegularAt (a p).val (q, t) → q ∈ U) :
    ∀ᶠ w : P.X × OpenUnit in 𝓝 (p, t), w.1 ∈ s →
      ∀ q, ¬ CylinderMovie.RegularAt (a w.1).val (q, w.2) → q ∈ U := by
  have hk := ((ha.singularLocus_compact hs).inter_right
    (ho.isClosed_compl.preimage (f := fun z => z.2.1)
      (continuous_fst.comp continuous_snd))).image
    (f := fun z => (z.1, z.2.2))
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds
    (x := (p, t)) (by
      rintro ⟨⟨_, q, _⟩, ⟨⟨_, hg⟩, hq⟩, h⟩
      cases h; exact hq (hu q hg))]
    with w hw hp q hq
  exact by_contradiction fun hn => hw ⟨(w.1, q, w.2), ⟨⟨hp, hq⟩, hn⟩, rfl⟩

theorem PictureFamily.regular_near (ha : PictureFamily P s a) (hs : IsCompact s)
    {p : P.X} {t : OpenUnit} (hg : CylinderMovie.Regular (a p).val t) :
    ∀ᶠ w : P.X × OpenUnit in 𝓝 (p, t), w.1 ∈ s → CylinderMovie.Regular (a w.1).val w.2 := by

  filter_upwards [ha.watch hs (p := p) (t := t) isOpen_empty
    (fun q h => h (hg q))] with w hw hp q
  exact by_contradiction (hw hp q)

end

structure InitialSlice (a : Movie K x y) (t : OpenUnit) : Prop where
  regular : ∀ u ≤ t, CylinderMovie.Regular a.val u
  still : ∀ u ≤ t, ∀ q, a.val.field (q, u) = still x (q, u)

structure FinalSlice (a : Movie K x y) (t : OpenUnit) : Prop where
  regular : ∀ u ≥ t, CylinderMovie.Regular a.val u
  still : ∀ u ≥ t, ∀ q, a.val.field (q, u) = still y (q, u)

section
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)}

lemma PictureFamily.first (ha : PictureFamily P s a) (hs : IsCompact s) :
    ∀ᶠ t in startFilter, ∀ p ∈ s, InitialSlice (a p) t := by
  obtain ⟨t, ht⟩ := eventually_startFilter.mp
    (ha.initialSlice.and (misses_startFilter ((dot_graph ha.regularFamily hs).image
      (continuous_snd.comp continuous_snd))))
  refine eventually_startFilter.mpr ⟨t, fun v hv p hp =>
    ⟨fun u hu q =>
      ⟨fun h => (ht u (hu.trans_lt hv)).2 ⟨(p, q, u), ⟨hp, h⟩, rfl⟩,
        lit_of_still ((ht u (hu.trans_lt hv)).1 p hp q)⟩,
      fun u hu => (ht u (hu.trans_lt hv)).1 p hp⟩⟩

lemma PictureFamily.last (ha : PictureFamily P s a) (hs : IsCompact s) :
    ∀ᶠ t in endFilter, ∀ p ∈ s, FinalSlice (a p) t := by
  obtain ⟨t, ht⟩ := eventually_endFilter.mp
    (ha.finalSlice.and (misses_endFilter ((dot_graph ha.regularFamily hs).image
      (continuous_snd.comp continuous_snd))))
  refine eventually_endFilter.mpr ⟨t, fun v hv p hp =>
    ⟨fun u hu q =>
      ⟨fun h => (ht u (hv.trans_le hu)).2 ⟨(p, q, u), ⟨hp, h⟩, rfl⟩,
        lit_of_still ((ht u (hv.trans_le hu)).1 p hp q)⟩,
      fun u hu => (ht u (hv.trans_le hu)).1 p hp⟩⟩

end

theorem InitialSlice.start {a : Movie K x y} {t} (ht : InitialSlice a t) :
    regularSlice a (ht.regular _ le_rfl) = x :=
  DecoratedTangle.ext (funext fun q => (gaugePull_mono (ht.still _ le_rfl q)).trans
    (congrFun (still_slice x t) q))

theorem FinalSlice.finish {a : Movie K x y} {t} (ht : FinalSlice a t) :
    regularSlice a (ht.regular _ le_rfl) = y :=
  DecoratedTangle.ext (funext fun q => (gaugePull_mono (ht.still _ le_rfl q)).trans
    (congrFun (still_slice y t) q))

end

end OAI.Geometry.Skein.CylinderMovie
