import OAI.Geometry.Skein.CylinderMovie.Families
import OAI.Geometry.Skein.CylinderMovie.MovingPlacements

/-!
Restriction to a fixed slot commutes with splicing and separates the components of paired movies.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein SeparatingCut TangleCategory EnhancedSewing FramedFamily PhasedTangle
  Manifold.TransverseHeight BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

section
variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)}
variable (F : Insertion b c) (i : ι)
variable {p q : DecoratedTangle c}

abbrev slotMap (F : Insertion b c) (i : ι) (z : (CylinderMovie.cylinder (M i)).X) :
    (CylinderMovie.cylinder N).X :=
  ((F.placements i).f z.1, z.2)

abbrev slotMapGauge (F : Insertion b c) (i : ι) (z : (CylinderMovie.cylinder (M i)).X) :=
  F.gauges i z.1

abbrev slotImage (F : Insertion b c) (i : ι) := range (slotMap F i)

def takeSlot (F : Insertion b c) (i : ι) (a : Picture K N) : Picture K (M i) :=
  BallGerm.restriction _ (slotMap F i) (slotMapGauge F i) a

abbrev slotMapLook :=
  gaugePull (CylinderMovie.Ambient (M i)) (B := CylinderMovie.Ambient N) (slotMap F i)
    (slotMapGauge F i)

lemma mem_slotImage {z} : z ∈ slotImage F i ↔ z.1 ∈ range (F.placements i).f :=
  ⟨by rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩, by rintro ⟨q, h⟩; exact ⟨(q, z.2), Prod.ext h rfl⟩⟩

lemma slotMap_still (x : ∀ i, DecoratedTangle (b i)) :
    slotMapLook F i (still (F.insert x)) = still (x i) :=
  look_still F x i

def slotMapPlace :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder (M i))
      (CylinderMovie.cylinder N) where
  f := slotMap F i
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval _)
      (Manifold.Orientation.withOpenInterval _) _
    rw [Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.withOpenInterval_eq]
    exact (F.placements i).preservesOrientation.prod
      (Manifold.Orientation.PreservesOrientation.identity _)
  inj := fun {z w} e => by
    have t := congrArg Prod.snd e
    exact Prod.ext ((F.placements i).inj (congrArg Prod.fst e)) t

lemma slotMap_supported (a : Movie K p q) :
    AdmissiblePullback (U := CylinderMovie.cylinder (M i)) (slotMap F i) a.val :=
  admissiblePullback_place (slotMapPlace F i) a.admissible

lemma take_spec (a : Movie K p q) :
    Restriction (slotMap F i) (slotMapGauge F i) a.val (takeSlot F i a.val) :=
  (slotMap_supported F i a).isRestriction a.admissible _

lemma slotMap_compatibleGauge :
    GaugeOn h (ambientWeight (b i)) (ambientWeight c ∘ slotMap F i) (slotMapGauge F i) univ :=
  (F.gaugeOn i).comp continuous_fst.continuousOn (mapsTo_univ ..)

lemma take_admissible (a : Movie K p q) :
    Admissible h (ambientWeight (b i)) (takeSlot F i a.val) :=
  (take_spec F i a).admissible (slotMap_supported F i a) a.admissible (slotMap_compatibleGauge ..)

variable {x y z : ∀ i, DecoratedTangle (b i)}

lemma take_still {p : (CylinderMovie.cylinder (M i)).X} {a : Picture K N}
    (h : a.field (slotMap F i p) = still (F.insert x) (slotMap F i p)) :
    (takeSlot F i a).field p = still (x i) p :=
  (gaugePull_mono h).trans (congrFun (slotMap_still ..) _)

def UniformAtInfinity (a : Movie K p q) :=
  ∀ᶠ r in cocompact (M i).inside.X, ∀ t,
    a.val.field ((F.placements i).f r, t) = still p ((F.placements i).f r, t)

def takeMovie (F : Insertion b c) (i : ι) (a : Movie K (F.insert x) (F.insert y))
    (ha : UniformAtInfinity F i a) : Movie K (x i) (y i) :=
  ⟨takeSlot F i a.val, take_admissible F i a,
    a.endCondition.initialSlice.mono (fun _ h _ => take_still F i (h _)),
    a.endCondition.finalSlice.mono (fun _ h _ => take_still F i (h _)),
    ha.mono (fun _ h t => take_still F i (h t))⟩

variable {F}

lemma joint_uniformAtInfinity (h : F.CoversTarget) (a : Movie K p q) : UniformAtInfinity F i a :=
  (h.closed i).tendsto_cocompact.eventually a.endCondition.off

abbrev restriction (h : F.CoversTarget) (a : Movie K (F.insert x) (F.insert y)) :
    Movie K (x i) (y i) :=
  takeMovie F i a (joint_uniformAtInfinity i h a)

lemma slotImage_clopen (h : F.CoversTarget) : IsClopen (slotImage F i) := by
  rw [show slotImage F i = Prod.fst ⁻¹' range (F.placements i).f from Set.ext
      fun _ => mem_slotImage ..]
  exact (show IsClopen _ from ⟨(h.closed i).isClosed_range,
    (F.placements i).embedding.isOpen_range⟩).preimage continuous_fst

lemma slotImage_stationary (h : F.CoversTarget) (hs : IsPreconnected s)
    (a : P.X → Picture K N) :
    FixedCenters P s a (fun _ => slotImage F i) :=
  fun f hc _ p hp q hq he =>
    (hs.image f hc).subset_isClopen (slotImage_clopen i h) ⟨_, ⟨p, hp, rfl⟩, he⟩ ⟨q, hq, rfl⟩

lemma PictureFamily.sectors [Finite ι] {x y : P.X → ∀ i, DecoratedTangle (b i)}
    {a : ∀ p, Movie K (F.insert (x p)) (F.insert (y p))}
    (ha : PictureFamily P s a) (h : F.CoversTarget) (hs : IsPreconnected s) :
    PictureFamily P s (fun p => CylinderMovie.restriction i h (a p)) := by
  have guide :
      PullbackFamily (U := CylinderMovie.cylinder (M i)) P s (fun _ => slotMap F i)
        (fun p => (a p).val) :=
    ⟨fun p _ => slotMap_supported F i (a p),
      fun _ _ => ((place_here (slotMapPlace F i) _).smoothAt.comp smoothAt_snd).smoothGermWithin,
      slotImage_stationary i h hs _⟩
  refine ⟨h.pull ha.start i, h.pull ha.finish i,
    guide.diagramFamily (g := fun _ => slotMapGauge F i) ha.regularFamily
      ((slotMap_compatibleGauge F i).comp continuous_snd.continuousOn (mapsTo_univ ..))
      (fun _ _ => take_spec ..), ?_, ?_, ?_⟩
  · exact ha.initialSlice.mono fun _ e p hp _ => take_still F i (e p hp _)
  · exact ha.finalSlice.mono fun _ e p hp _ => take_still F i (e p hp _)
  · exact ((h.closed i).tendsto_cocompact.eventually ha.off).mono
      fun _ e p hp t => take_still F i (e p hp t)

/-- Sign for putting this sector last. -/
def slotDegree (F : Insertion b c) (i : ι) (a : Picture K N) :=
  Algebra.KoszulSign.unshuffle LabeledGerm.gradeZ (LabeledGerm.center ⁻¹' slotImage F i)
    a.labeledGerms

lemma slotDegree_eq (a : Picture K N) :
    slotDegree F i a = shuffleSign a (slotImage F i) univ := by
  rw [shuffleSign, Algebra.KoszulSign.relativeSign, Algebra.KoszulSign.restrict_all
      (s := LabeledGerm.center ⁻¹' univ) (fun _ _ => trivial)]
  rfl

lemma restriction_motion [Finite ι] {a a' : Movie K (F.insert x) (F.insert y)}
    (hF : F.CoversTarget) (hm : Motion h (ambientWeight c) a.val a'.val) :
    Motion h (ambientWeight (b i)) (takeSlot F i a.val) (takeSlot F i a'.val) ∧
    slotDegree F i a.val = slotDegree F i a'.val := by
  obtain ⟨k, rfl, rfl, hk⟩ := motion_iff_pictureFamily.mp hm
  rw [slotDegree_eq, slotDegree_eq]
  have hs : IsPreconnected unitIntervalSet := isPreconnected_Icc
  exact ⟨(hk.sectors i hF hs).motion,
    hk.regularFamily.shuffleSign_eq (w := fun _ => univ)
      (slotImage_stationary i hF hs _) (fun _ _ _ _ _ _ _ _ => trivial)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩⟩

lemma restriction_trace (a : Movie K p q) (x : OpenUnit → ∀ i, DecoratedTangle (b i))
    (ha : Traces (fun t => F.insert (x t)) a.val) :
    Traces (fun t => x t i) (takeSlot F i a.val) where
  pins := by
    have e := (take_spec F i a).labeledGerms
    rw [GermDiagram.marked, ha.pins, Algebra.KoszulSign.restrict_nil] at e
    exact List.map_eq_nil_iff.mp e
  slices t := by
    rw [← F.pull_insert, ← ha.slices]
    funext r
    rw [CylinderMovie.slice, ← (take_spec F i a).pull_mark, CylinderMovie.slice,
      gaugePull_comp (i := slotMap F i) smooth_sliceInclusion (place_here (slotMapPlace F i) _).smoothAt,
      gaugePull_comp (place_here (F.placements i) _).smoothAt smooth_sliceInclusion,
      mul_one, show (1 : N.inside.X → Circle) ∘ (F.placements i).f = 1 from rfl, one_mul]
    rfl

variable (F)

lemma slotImage_time (r : OpenUnit → OpenUnit) :
    (LabeledGerm.map (K := K) _ (timeMap N r)) ⁻¹' (LabeledGerm.center ⁻¹' slotImage F i) =
      LabeledGerm.center ⁻¹' slotImage F i := by
  ext p; rw [mem_preimage, mem_preimage, LabeledGerm.center_map, mem_preimage,
    mem_slotImage, mem_slotImage]; rfl

lemma slotMap_pullTimeField {r} (hr : ∀ t, SmoothAt openUnitInterval openUnitInterval r t)
    (a : Field (CylinderMovie.Ambient N)) :
    pullTimeField (M i) r (slotMapLook F i a) = slotMapLook F i (pullTimeField N r a) := by
  have h z : SmoothAt (CylinderMovie.Ambient (M i)) (CylinderMovie.Ambient N) (slotMap F i) z :=
    (place_here (slotMapPlace F i) z).smoothAt
  funext z
  unfold pullTimeField slotMapLook
  rw [gaugePull_comp (smooth_timeMap (hr _)) (h _), gaugePull_comp (h _) (smooth_timeMap (hr _)),
    mul_one, show (1 : (CylinderMovie.cylinder N).X → Circle) ∘ slotMap F i = 1 from rfl, one_mul]
  rfl

lemma slotMap_time_pin (r : OpenUnit → OpenUnit)
    (l : List (LabeledGerm K (CylinderMovie.cylinder (M i)))) :
    (l.map (LabeledGerm.map _ (slotMap F i))).map (LabeledGerm.map _ (timeMap N r)) =
      (l.map (LabeledGerm.map _ (timeMap (M i) r))).map (LabeledGerm.map _ (slotMap F i)) := by
  rw [List.map_map, List.map_map, ← LabeledGerm.map_comp, ← LabeledGerm.map_comp]
  rfl

lemma take_spliced [HasMovieOperations] (a : Movie K (F.insert y) q) (g : Movie K p (F.insert y)) :
    Spliced (takeSlot F i a.val) (y i) (takeSlot F i g.val)
      (takeSlot F i (splice a g).val) where
  lower :=
    (slotMap_pullTimeField F i (fun t => LocalDiffeoAt.smoothAt (pos_lower t).regular) _).trans
      (congrArg _ (splice_spec a g).lower)
  upper :=
    (slotMap_pullTimeField F i (fun t => LocalDiffeoAt.smoothAt (pos_upper t).regular) _).trans
      (congrArg _ (splice_spec a g).upper)
  seam _ := take_still F i ((splice_spec a g).seam _)
  pins := by
    refine (slotMap_supported F i (splice a g)).list_inj (splice a g).admissible ?_ ?_
    · rw [(take_spec F i _).labeledGerms, List.map_append, ← slotMap_time_pin, ← slotMap_time_pin,
        (take_spec F i _).labeledGerms, (take_spec F i _).labeledGerms]
      unfold GermDiagram.marked
      rw [(splice_spec a g).pins, Algebra.KoszulSign.restrict_append,
          Algebra.KoszulSign.restrict_map, Algebra.KoszulSign.restrict_map, slotImage_time,
          slotImage_time]
    · rw [(take_spec F i _).labeledGerms]
      exact fun _ hi => (Algebra.KoszulSign.mem_restrict.mp hi).1

variable {F} in
lemma restriction_splice [HasMovieOperations] (h : F.CoversTarget)
    (a : Movie K (F.insert y) (F.insert z)) (g : Movie K (F.insert x) (F.insert y)) :
    CylinderMovie.restriction i h (splice a g) = splice (CylinderMovie.restriction i h a)
      (CylinderMovie.restriction i h g) :=
  eq_splice _ _ _ (take_spliced F i a g)

lemma evaluate_splice [HasMovieOperations] {r : DecoratedTangle c} (a : Movie K q r)
    (g : Movie K p q) :
    slotDegree F i (splice a g).val =
      slotDegree F i a.val * slotDegree F i g.val *
        koszulSign (weight LabeledGerm.gradeZ (a.val.marked (slotImage F i)))
            (weight LabeledGerm.gradeZ (g.val.marked (slotImage F i)ᶜ)) := by
  rw [slotDegree, (splice_spec a g).pins, Algebra.KoszulSign.unshuffle_append,
      Algebra.KoszulSign.unshuffle_map, Algebra.KoszulSign.unshuffle_map,
    Algebra.KoszulSign.restrict_map, Algebra.KoszulSign.restrict_map, weight_mapLabeledGerm, weight_mapLabeledGerm, preimage_compl, slotImage_time, slotImage_time]
  rfl

lemma take_weight (a : Movie K p q) :
    weight LabeledGerm.gradeZ (a.val.marked (slotImage F i)) = (takeSlot F i a.val).degree.1 := by
  rw [GermDiagram.degree_fst, ← (take_spec F i a).labeledGerms, weight_mapLabeledGerm]

lemma degree_fst (a : Movie K p q) : (CylinderMovie.degree a).1 = a.val.degree.1 :=
  add_zero _

lemma take_reorderPins {a a' : Movie K p q} {c} (e : SignedPermutation a.val c a'.val) {r}
    (he : ViaZ (a.val.marked (slotImage F i)) (a'.val.marked (slotImage F i)) r) :
    SignedPermutation (takeSlot F i a.val) r (takeSlot F i a'.val) :=
  (take_spec ..).signedPermutation (take_spec ..) (slotMap_supported F i a) a.admissible e.1 he

lemma slotImage_disjoint {i j} (e : i ≠ j) : Disjoint (slotImage F i) (slotImage F j) :=
  disjoint_left.mpr fun _ h k =>
    disjoint_left.mp (F.disjoint_ranges e) ((mem_slotImage ..).mp h) ((mem_slotImage ..).mp k)

lemma marked_slotImage (a : Picture K (M i)) :
    Algebra.KoszulSign.restrict (a.labeledGerms.map (LabeledGerm.map _ (slotMap F i)))
      (LabeledGerm.center ⁻¹' slotImage F i) =
      a.labeledGerms.map (LabeledGerm.map _ (slotMap F i)) := by
  refine Algebra.KoszulSign.restrict_all ?_
  intro j hj
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨_, (LabeledGerm.center_map ..).symm⟩

lemma marked_other (a : Picture K (M i)) {j} (e : i ≠ j) :
    Algebra.KoszulSign.restrict (a.labeledGerms.map (LabeledGerm.map _ (slotMap F i)))
      (LabeledGerm.center ⁻¹' slotImage F j) = [] := by
  refine Algebra.KoszulSign.restrict_none ?_
  intro p hp h
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  exact disjoint_right.mp (slotImage_disjoint F e) h ⟨_, (LabeledGerm.center_map ..).symm⟩

end

section
variable {M : Bool → Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)}
  {F : Insertion b c}
variable {p q : DecoratedTangle c}
variable {x y z : ∀ i, DecoratedTangle (b i)}

/-- Sufficient splitting criterion. -/
structure SplitsPair (F : Insertion b c) {x y : ∀ i, DecoratedTangle (b i)}
    (a : Movie K (F.insert x) (F.insert y)) : Prop where
  uniformAtInfinity (i) : UniformAtInfinity F i a
  dots : a.val.centers ⊆ slotImage F false ∪ slotImage F true
  out : EqOn a.val.field (still (F.insert x)) (slotImage F false ∪ slotImage F true)ᶜ

lemma joint_union (h : F.CoversTarget) :
    slotImage F false ∪ slotImage F true = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨i, r, hr⟩ := h.slot z.1
  have hz := (mem_slotImage ..).mpr ⟨r, hr⟩
  cases i
  · exact Or.inl hz
  · exact Or.inr hz

lemma splits_joint (h : F.CoversTarget) (a : Movie K (F.insert x) (F.insert y)) :
    SplitsPair F a :=
  ⟨fun i => joint_uniformAtInfinity i h a,by rw [joint_union h]; exact subset_univ _,
    by rw [joint_union h,compl_univ]; exact eqOn_empty ..⟩

namespace SplitsPair
variable {a : Movie K (F.insert x) (F.insert y)}

abbrev portion (h : SplitsPair F a) (i) :=
  takeMovie F i a (h.uniformAtInfinity i)

lemma left_marked (h : SplitsPair F a) :
    a.val.marked (slotImage F false) = a.val.marked (slotImage F true)ᶜ := by
  refine Algebra.KoszulSign.restrict_congr fun i hi => ?_
  exact ⟨fun h => disjoint_left.mp (slotImage_disjoint F (by decide)) h,
    fun e => (h.dots ⟨i, hi, rfl⟩).resolve_right e⟩

lemma field (h : SplitsPair F a) {v : Picture K N}
    (hv : BinaryPlaced F (h.portion false).val (h.portion true).val v) :
    a.val.field = v.field := by
  funext z
  by_cases hz : z ∈ slotImage F false ∪ slotImage F true
  · rcases hz with ⟨r,rfl⟩|⟨r,rfl⟩
    · exact (gaugePull_cancel (g := slotMapGauge F false)
        (place_here (slotMapPlace F false) _).bij.2).mp
          (congrFun ((take_spec F false a).pull_mark.trans hv.fst.symm) _)
    · exact (gaugePull_cancel (g := slotMapGauge F true)
        (place_here (slotMapPlace F true) _).bij.2).mp
          (congrFun ((take_spec F true a).pull_mark.trans hv.snd.symm) _)
  · rw [h.out hz, hv.out (x false) (x true) (show z ∈ _ from ?_), applyBinary, both_eta]
    exact fun e => hz (e.imp (mem_slotImage ..).mpr (mem_slotImage ..).mpr)

theorem pair [HasMovieOperations] (h : SplitsPair F a) :
    SignedPermutation a.val (slotDegree F true a.val)
      (placeBinary F (h.portion false) (h.portion true)).val := by
  refine ⟨h.field (placeBinary_spec ..), ?_⟩
  rw [(placeBinary_spec ..).pins]
  change ViaZ _ ((takeSlot F false a.val).labeledGerms.map (LabeledGerm.map _ (slotMap F false)) ++
    (takeSlot F true a.val).labeledGerms.map (LabeledGerm.map _ (slotMap F true))) _
  rw [(take_spec F false a).labeledGerms, (take_spec F true a).labeledGerms, h.left_marked]
  exact Algebra.KoszulSign.signedPerm_restrict ..

end SplitsPair

lemma restriction_pair [HasMovieOperations] (h : F.CoversTarget)
    (a : Movie K (F.insert x) (F.insert y)) :
    SignedPermutation a.val (slotDegree F true a.val)
      (placeBinary F (CylinderMovie.restriction false h a)
          (CylinderMovie.restriction true h a)).val :=
  (splits_joint h a).pair

lemma restriction_evaluate_splice [HasMovieOperations] (h : F.CoversTarget)
    (a : Movie K (F.insert y) (F.insert z)) (g : Movie K (F.insert x) (F.insert y)) :
    slotDegree F true (splice a g).val =
      slotDegree F true a.val * slotDegree F true g.val *
        koszulSign (CylinderMovie.degree (CylinderMovie.restriction true h a)).1
          (CylinderMovie.degree (CylinderMovie.restriction false h g)).1 := by
  rw [evaluate_splice, ← (splits_joint h g).left_marked,
    take_weight, take_weight, degree_fst, degree_fst]
  rfl

lemma restriction_reorderPins (h : F.CoversTarget)
    {a a' : Movie K (F.insert x) (F.insert y)}
    {c} (e : SignedPermutation a.val c a'.val) :
    ∃ r s, SignedPermutation (CylinderMovie.restriction false h a).val r
      (CylinderMovie.restriction false h a').val ∧
           SignedPermutation (CylinderMovie.restriction true h a).val s
             (CylinderMovie.restriction true h a').val ∧
           slotDegree F true a.val * (r*s) = c * slotDegree F true a'.val := by
  obtain ⟨r, hr⟩ := e.exists_via (slotImage F false)
  obtain ⟨s, hs⟩ := e.exists_via (slotImage F true)
  refine ⟨_, _, take_reorderPins _ _ e hr, take_reorderPins _ _ e hs,
    Algebra.KoszulSign.unshuffle_change (s := LabeledGerm.center ⁻¹' slotImage F true) a.admissible.nodup e.2 ?_ hs⟩
  rw [(splits_joint h a).left_marked, (splits_joint h a').left_marked] at hr
  exact hr

lemma evaluate_nil {a : Picture K N} (he : a.labeledGerms = []) :
    slotDegree F true a = 1 := by rw [slotDegree,he,Algebra.KoszulSign.unshuffle]

variable {a : Picture K (M false)} {g : Picture K (M true)}

lemma BinaryPlaced.evaluate {v} (hp : BinaryPlaced F a g v) :
    slotDegree F true v = 1 := by
  rw [slotDegree, hp.pins, Algebra.KoszulSign.unshuffle_append_all]
  · refine Algebra.KoszulSign.unshuffle_none ?_
    intro i hi h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact disjoint_right.mp (slotImage_disjoint F (by decide : false ≠ true))
      h ⟨_, (LabeledGerm.center_map ..).symm⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨_, (LabeledGerm.center_map ..).symm⟩

lemma BinaryPlaced.restrict_slots {v : Movie K p q} (hp : BinaryPlaced F a g v.val) :
    takeSlot F false v.val = a ∧ takeSlot F true v.val = g := by
  have e : v.val.labeledGerms =
      a.labeledGerms.map (LabeledGerm.map _ (slotMap F false)) ++ g.labeledGerms.map (LabeledGerm.map _ (slotMap F true)) :=
    hp.pins
  constructor
  · refine (slotMap_supported F false v).unique v.admissible (take_spec ..) ⟨hp.fst, ?_⟩
    rw [GermDiagram.marked, e, Algebra.KoszulSign.restrict_append, marked_slotImage,
        marked_other _ _ _ (by decide), List.append_nil]
  · refine (slotMap_supported F true v).unique v.admissible (take_spec ..) ⟨hp.snd, ?_⟩
    rw [GermDiagram.marked, e, Algebra.KoszulSign.restrict_append, marked_slotImage,
        marked_other _ _ _ (by decide), List.nil_append]

variable {r s : DecoratedTangle (b false)} {u v : DecoratedTangle (b true)}

/-- Tuple-end version, giving a convenient formula for any `IsotopyAndSwapInvariant` function. -/
lemma SplitsPair.evaluate [HasMovieOperations] {a : Movie K (applyBinary F r u) (applyBinary F s v)}
    (h : SplitsPair F a)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {k : Movie K (applyBinary F r u) (applyBinary F s v) → Z} (hk : IsotopyAndSwapInvariant k) :
    k a = slotDegree F true a.val • k (placeBinary F (h.portion false) (h.portion true)) :=
  hk.signedPermutation h.pair

lemma SplitsPair.skeinClass [HasMovieOperations] {a : Movie K (applyBinary F r u)
      (applyBinary F s v)}
    (h : SplitsPair F a) :
    SkeinClass a = slotDegree F true a.val •
      SkeinClass (placeBinary F (h.portion false) (h.portion true)) :=
  h.evaluate classOf_respectsRelations.toIsotopyAndSwapInvariant

end

variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
  {F : Unary b c}

lemma from_placeUnary [HasMovieOperations] (a : Movie K (applyUnary F x) (applyUnary F y))
    (hs : UniformAtInfinity F () a)
    (hd : a.val.centers ⊆ slotImage F ())
    (he : EqOn a.val.field (still (applyUnary F x)) (slotImage F ())ᶜ) :
    ∃ v : Movie K x y, a = placeUnary F v := by
  refine ⟨takeMovie F () a hs, eq_placeUnary _ _ _ ⟨(take_spec F () a).pull_mark, ?_, ?_⟩⟩
  · exact ((take_spec F () a).labeledGerms.trans (Algebra.KoszulSign.restrict_all fun i hi => hd
          ⟨i, hi, rfl⟩)).symm
  · intro z q hq
    exact (he (mt (mem_slotImage ..).mp hq)).trans (gaugePull_mono (frame_out _ x z hq))

end

end OAI.Geometry.Skein.CylinderMovie
