import OAI.Geometry.Skein.CylinderMovie.SignedCuts
import OAI.Geometry.Skein.FramingTransport

/-!
Restricting to a moving placement recovers its movie and controls cuts, support and the order of
marks.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight
  BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {x y : DecoratedTangle b}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

abbrev frameMap (F : Unary b c) := (F.placements ()).f

abbrev frameRange (F : Unary b c) := range (frameMap F)

abbrev readFrame (F : Unary b c) :=
  gaugePull (B := Inner N) (Inner M) (frameMap F) (F.gauges ())

lemma frame_localDiffeo (F : Unary b c) (q) :
    LocalDiffeoAt (Inner M) (Inner N) (frameMap F) q :=
  place_here _ _

lemma read_cancel (F : Unary b c) {p p' : Field (Inner N)} {q} :
    readFrame F p q = readFrame F p' q ↔
      p (frameMap F q) = p' (frameMap F q) :=
  gaugePull_cancel (frame_localDiffeo F q).bij.2

lemma read_applyUnary (F : Unary b c) (x) : readFrame F (applyUnary F x).field = x.field :=
  F.pull_insert _ _

lemma frame_out (F : Unary b c) (x y : DecoratedTangle b) :
    EqOn (applyUnary F x).field (applyUnary F y).field (frameRange F)ᶜ :=
  (F.insert_eq_off _ _).mono (compl_subset_compl.mpr (iUnion_subset fun _ => subset_rfl))

lemma frame_eq (F : Unary b c) (x z : DecoratedTangle b) {p}
    (h : readFrame F p = x.field)
    (e : EqOn p (applyUnary F z).field (frameRange F)ᶜ) :
    p = (applyUnary F x).field := by
  funext q
  by_cases hq : q ∈ frameRange F
  · obtain ⟨q, rfl⟩ := hq
    exact (read_cancel F).mp (by rw [h, read_applyUnary])
  · exact (e hq).trans (frame_out F z x hq)

/-- Smoothness of an operation on open movie time. -/
abbrev OperationFamily (f : OpenUnit → Unary b c) :=
  InsertionFamilyOn openUnitInterval univ f

lemma OperationPath.operationFamily {F G : Unary b c} (r : OperationPath F G) :
    OperationFamily (r.curve ∘ Subtype.val) :=
  r.smoothFamily.reparam ⟨fun t _ => ⟨t.property.1.le, t.property.2.le⟩,
    fun t _ => (pos_localDiffeo t).smoothAt.smoothGermWithin⟩

variable {f : OpenUnit → Unary b c}

lemma OperationFamily.map_smooth (hf : OperationFamily f) (z) :
    SmoothAt (Ambient M) (Ambient N) (operationPathMap f) z :=
  (((hf.smooth () z.swap trivial).smoothAt univ_mem).comp
      (A := Ambient M) (B := openUnitInterval.prod (Inner M))
      (f := Prod.swap) (x := z) (smoothAt_snd.pair smoothAt_fst)).pair smoothAt_snd

lemma OperationFamily.map_pos (hf : OperationFamily f) (z) :
    Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
      (CylinderMovie.cylinder N).orientation (operationPathMap f) z := by
  change Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.withOpenInterval _)
    (Manifold.Orientation.withOpenInterval _) _ _
  rw [Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.withOpenInterval_eq]
  exact Manifold.Orientation.positiveAt_skew_left
    (smoothAt_fst.comp (hf.map_smooth z))
    (((f z.2).placements ()).preservesOrientation.pointwise z.1) ((Manifold.Orientation.PreservesOrientation.identity _).pointwise z.2)

lemma operationPathMap_injective (f : OpenUnit → Unary b c) :
    Injective (operationPathMap f) := by
  rintro ⟨x, t⟩ ⟨y, u⟩ e
  obtain rfl : t = u := congrArg Prod.snd e
  exact Prod.ext (((f t).placements ()).inj (congrArg Prod.fst e)) rfl

def OperationFamily.place (hf : OperationFamily f) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder N) :=
  ⟨operationPathMap f, Manifold.Orientation.positive_of hf.map_pos, operationPathMap_injective _⟩

lemma OperationFamily.localDiffeo (hf : OperationFamily f) (z) :
    LocalDiffeoAt (Ambient M) (Ambient N) (operationPathMap f) z :=
  (hf.map_pos z).regular

lemma mem_operationPathMap (f : OpenUnit → Unary b c) {z} :
    z ∈ range (operationPathMap f) ↔ z.1 ∈ frameRange (f z.2) :=
  ⟨by rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩,
    by rintro ⟨q,hq⟩; exact ⟨(q,z.2),Prod.ext hq rfl⟩⟩

lemma OperationFamily.compatibleGauge (hf : OperationFamily f) :
    GaugeOn h (ambientWeight b) (ambientWeight c ∘ operationPathMap f)
      (operationPathGauge f) univ :=
  (hf.gauge ()).comp continuous_swap.continuousOn (fun _ _ => trivial)

abbrev pullSlotField (f : OpenUnit → Unary b c) :=
  gaugePull (Ambient M) (B := Ambient N) (operationPathMap f) (operationPathGauge f)

lemma OperationFamily.slice_look (hf : OperationFamily f) (p) (t) :
    CylinderMovie.slice t (pullSlotField f p) = readFrame (f t) (CylinderMovie.slice t p) := by
  funext q
  rw [CylinderMovie.slice, pullSlotField, readFrame, CylinderMovie.slice,
    gaugePull_comp smooth_sliceInclusion (hf.map_smooth _),
    gaugePull_comp (frame_localDiffeo (f t) _).smoothAt smooth_sliceInclusion,
    mul_one, show (1 : N.inside.X → Circle) ∘ frameMap (f t) = 1 from rfl,
    one_mul]
  rfl

lemma OperationFamily.supported (hf : OperationFamily f) {p q : DecoratedTangle c}
    (a : Movie K p q) :
    AdmissiblePullback (U := CylinderMovie.cylinder M) (operationPathMap f) a.val :=
  admissiblePullback_place hf.place a.admissible

section
variable {b : P.X → Background h M} {c : P.X → Background h N}
  {f : ∀ p, OpenUnit → Unary (b p) (c p)}

abbrev SmoothOperationPaths (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M} {c : P.X → Background h N}
    (f : ∀ p, OpenUnit → Unary (b p) (c p)) :=
  InsertionFamilyOn (P.prod openUnitInterval) (Prod.fst ⁻¹' s) (fun z => f z.1 z.2)

lemma SmoothOperationPaths.operationFamily (hf : SmoothOperationPaths P s f) {p} (hp : p ∈ s) :
    OperationFamily (f p) :=
  hf.reparam (r := fun t => (p, t))
    ⟨fun _ _ => hp, fun _ _ => ((smoothAt_const _).pair smoothAt_id).smoothGermWithin⟩

private lemma car_turn :
    SmoothChangeOn (P.prod (Ambient M)) ((P.prod openUnitInterval).prod (Inner M))
      (Prod.fst ⁻¹' s) (Prod.fst ⁻¹' Prod.fst ⁻¹' s) sweepRotate :=
  ⟨fun _ h => h, fun _ _ => smoothAt_sweepRotate.smoothGermWithin⟩

lemma SmoothOperationPaths.smoothOn (hf : SmoothOperationPaths P s f)
    (z : P.X × (CylinderMovie.cylinder M).X) (hz : z.1 ∈ s) :
    SmoothGermWithin (P.prod (Ambient M)) (Ambient N)
      (fun z => operationPathMap (f z.1) z.2) (Prod.fst ⁻¹' s) z :=
  ((hf.smooth () (sweepRotate z) hz).comp (x := z)
    (car_turn.smooth z hz) hz self_mem_nhdsWithin).pair smoothAt_snd.snd.smoothGermWithin

lemma SmoothOperationPaths.compatibleGauge (hf : SmoothOperationPaths P s f) :
    GaugeOn h
      (fun z : P.X × (CylinderMovie.cylinder M).X => ambientWeight (b z.1) z.2)
      (fun z => ambientWeight (c z.1) (operationPathMap (f z.1) z.2))
      (fun z => operationPathGauge (f z.1) z.2) (Prod.fst ⁻¹' s) :=
  (hf.gauge ()).comp (car_turn (s := s)).cts car_turn.maps

end

lemma supp_slice (a : Movie K x y) {z} (he : z ∉ a.val.centers) :
    z.1 ∈ TangleCategory.support (CylinderMovie.slice z.2 a.val.field).frame ↔ z ∈ TangleCategory.support a.val.field.frame :=
  supp_sliceFrame (a.admissible.phaseCompatible _ he).regularFrame.surjective

lemma regular_of_slice (a : Movie K x y) {z} (he : z ∉ a.val.centers)
    (w : DecoratedTangle b) (e : CylinderMovie.slice z.2 a.val.field z.1 = w.field z.1) :
    CylinderMovie.RegularAt a.val z := by
  refine ⟨he, fun hz => ?_⟩
  have h := (supp_slice a he).mpr hz
  change _ ≠ 0 at h
  unfold Field.frame at h
  rw [e] at h ⊢
  exact (w.compatible _).regularFrame.surjective h

lemma UnaryPlaced.placedAlong {a : Picture K M} {k : Picture K N}
    {F : Unary b c} (h : UnaryPlaced F a k) :
    PlacedAlong (fun _ => F) a k where
  field := h.field
  pins := h.pins
  out x _ _ hq := (gaugePull_mono (h.out x hq)).trans (congrFun (still_slice _ _) _)

namespace PlacedAlong

variable {a : Picture K M} {k' : Picture K N}

lemma in_range (hd : PlacedAlong f a k') :
    k'.centers ⊆ range (operationPathMap f) := by
  rintro _ ⟨i, hi, rfl⟩
  rw [hd.pins] at hi
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨_, (LabeledGerm.center_map ..).symm⟩

lemma pullback_eq (hd : PlacedAlong f a k') :
    Restriction (operationPathMap f) (operationPathGauge f) k' a where
  pull_mark := hd.field
  labeledGerms := by
    rw [← hd.pins]
    symm; refine Algebra.KoszulSign.restrict_all ?_
    exact fun i hi => hd.in_range ⟨i, hi, rfl⟩

lemma read (hd : PlacedAlong f a k') (hf : OperationFamily f) (t) :
    readFrame (f t) (CylinderMovie.slice t k'.field) = CylinderMovie.slice t a.field := by
  rw [← hf.slice_look, pullSlotField, hd.field]

lemma intervalSign_eq (hd : PlacedAlong f a k') {l u} :
    intervalSign k' l u = intervalSign a l u := by
  have e (i : LabeledGerm K (CylinderMovie.cylinder M)) (t) :
      (LabeledGerm.map (CylinderMovie.cylinder N) (operationPathMap f) i).center ∈ below N t ↔ i.center ∈ below M t := by
    rw [LabeledGerm.center_map]
    rfl
  rw [intervalSign, shuffleSign, hd.pins, Algebra.KoszulSign.relativeSign_map]
  exact Algebra.KoszulSign.relativeSign_congr (fun i _ => e i l) (fun i _ => e i u)

end PlacedAlong

variable {g : OpenUnit → Unary c d}

lemma frame_nest (F : Unary b c) (G : Unary c d) :
    frameMap (nest G F) = frameMap G ∘ frameMap F := by
  rw [frameMap, nest_e]; rfl

lemma operationPath_nest :
    operationPathMap (fun t => nest (g t) (f t)) = operationPathMap g ∘ operationPathMap f :=
  funext fun z => Prod.ext (congrFun (frame_nest _ _) z.1) rfl

lemma PlacedAlong.off {a k'} (hd : PlacedAlong f (a : Picture K M) (k' : Picture K N))
    (hf : OperationFamily f) (t) (x : DecoratedTangle b) {S : Set M.inside.X}
    (h : EqOn (CylinderMovie.slice t a.field) x.field Sᶜ) :
    EqOn (CylinderMovie.slice t k'.field) (applyUnary (f t) x).field (frameMap (f t) '' S)ᶜ := by
  intro q hq
  by_cases hr : q ∈ frameRange (f t)
  · obtain ⟨q, rfl⟩ := hr
    rw [← read_cancel, hd.read hf, read_applyUnary]
    exact h (fun e => hq ⟨q, e, rfl⟩)
  exact hd.out x t hr

lemma PlacedAlong.trans {a : Picture K M} {v : Picture K N} {w : Picture K T}
    (d₁ : PlacedAlong f a v) (d₂ : PlacedAlong g v w)
    (hf : OperationFamily f) (hg : OperationFamily g) :
    PlacedAlong (fun t => nest (g t) (f t)) a w where
  field := by
    funext z
    have e :
        operationPathGauge (fun t => nest (g t) (f t)) = operationPathGauge g ∘ operationPathMap f *
          operationPathGauge f :=
      funext fun _ => congrFun (nest_g ..) _
    rw [operationPath_nest, e, ← gaugePull_comp (hf.map_smooth _) (hg.map_smooth _), d₂.field,
        d₁.field]
  pins := by rw [d₂.pins,d₁.pins,List.map_map,operationPath_nest,LabeledGerm.map_comp]
  out x t := by
    rw [nest_applyUnary, ← frameMap, frame_nest, range_comp]
    exact d₂.off hg _ _ (d₁.out x t)

variable {p q : DecoratedTangle c} {a : Movie K x y} {v : Movie K p q}

namespace PlacedAlong

lemma inject {a a' : Picture K M}
    (d : PlacedAlong f a v.val) (d' : PlacedAlong f a' v.val) (hf : OperationFamily f) :
    a = a' :=
  (hf.supported v).unique v.admissible d.pullback_eq d'.pullback_eq

lemma inject_reorderPins {p' q' : DecoratedTangle c} {v' : Movie K p' q'} {a a' : Picture K M}
    (d : PlacedAlong f a v.val) (d' : PlacedAlong f a' v'.val) (hf : OperationFamily f)
    {c} (h : SignedPermutation v.val c v'.val) :
    SignedPermutation a c a' := by
  refine d.pullback_eq.signedPermutation d'.pullback_eq (hf.supported v) v.admissible h.1 ?_
  rw [← d.pullback_eq.labeledGerms, ← d'.pullback_eq.labeledGerms, ← d.pins, ← d'.pins]
  exact h.2

lemma dots (d : PlacedAlong f a.val v.val) (hf : OperationFamily f) (z) :
    operationPathMap f z ∈ v.val.centers ↔ z ∈ a.val.centers :=
  (d.pullback_eq.centers (hf.supported v) _).symm

lemma regular_out (d : PlacedAlong f a.val v.val) {t r}
    (hr : r ∉ frameRange (f t)) : CylinderMovie.RegularAt v.val (r, t) :=
  regular_of_slice v (mt (fun e => (mem_operationPathMap f).mp (d.in_range e)) hr)
    (applyUnary (f t) x) (d.out x t hr)

lemma regularAt (d : PlacedAlong f a.val v.val) (hf : OperationFamily f) {z} :
    CylinderMovie.RegularAt v.val (operationPathMap f z) ↔ CylinderMovie.RegularAt a.val z := by
  have hs : z ∈ TangleCategory.support a.val.field.frame ↔ operationPathMap f z ∈ TangleCategory.support v.val.field.frame := by
    rw [← d.field]
    exact (hf.localDiffeo z).supp_iff
  constructor
  · intro h
    refine ⟨mt (d.dots hf z).mpr h.avoid, fun hz => ?_⟩
    rw [← d.read hf]
    exact (h.lit (hs.mp hz)).comp (frame_localDiffeo (f z.2) z.1).bij.2
  · intro h
    refine ⟨mt (d.dots hf z).mp h.avoid, fun hz y => ?_⟩
    have l := h.lit (hs.mpr hz)
    rw [← d.read hf] at l
    obtain ⟨_, he⟩ := l y
    exact ⟨_, he⟩

lemma regular_iff (d : PlacedAlong f a.val v.val) (hf : OperationFamily f) {t} :
    CylinderMovie.Regular v.val t ↔ CylinderMovie.Regular a.val t := by
  constructor
  · exact fun hg _ => (d.regularAt hf).mp (hg _)
  intro hg r
  by_cases hr : r ∈ frameRange (f t)
  · obtain ⟨r, rfl⟩ := hr
    exact (d.regularAt hf (z := (r, t))).mpr (hg r)
  exact d.regular_out hr

lemma regular (d : PlacedAlong f a.val v.val) (hf : OperationFamily f) {t} :
    CylinderMovie.Regular a.val t → CylinderMovie.Regular v.val t :=
  (d.regular_iff hf).mpr

lemma regularSlice_eq (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {t} (ht : CylinderMovie.Regular a.val t) :
    regularSlice v (d.regular hf ht) = applyUnary (f t) (regularSlice a ht) :=
  DecoratedTangle.ext (frame_eq _ _ x (d.read hf _) (d.out x t))

lemma mark {a : Picture K M} {v : Picture K N}
    (d : PlacedAlong f a v) (s) :
    v.marked s = (a.marked (operationPathMap f ⁻¹' s)).map (LabeledGerm.map _
        (operationPathMap f)) := by
  rw [d.pullback_eq.mark]
  exact Algebra.KoszulSign.restrict_congr fun i hi =>
    (and_iff_left (d.in_range ⟨i, hi, rfl⟩)).symm

lemma retime (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {r} (hr : AdmissibleReparametrization r a.val) :
    PlacedAlong (f ∘ r) (pullTime r a.val) (pullTime r v.val) := by
  have ht : AdmissibleReparametrization r v.val :=
    ⟨hr.smooth, hr.mono, fun t => (hr.positive_or_regular t).imp_right (d.regular hf)⟩
  have hg : OperationFamily (f ∘ r) :=
    hf.reparam ⟨mapsTo_univ .., fun _ _ => (hr.smooth _).smoothGermWithin⟩
  refine ⟨?_, ?_, ?_⟩
  · funext z
    rw [← hr.spec.pull_mark, ← d.field, ← ht.spec.pull_mark,
      gaugePull_comp (hg.map_smooth z) (ht.supported.smooth _),
      gaugePull_comp (hr.supported.smooth z) (hf.map_smooth _),
      show (1 : (CylinderMovie.cylinder N).X → Circle) ∘ operationPathMap (f ∘ r) = 1 from rfl,
      one_mul, mul_one]
    rfl
  · refine ht.supported.list_inj v.admissible ?_ ?_
    · rw [ht.spec.labeledGerms, d.mark, List.map_map, ← LabeledGerm.map_comp,
        show timeMap N r ∘ operationPathMap (f ∘ r) = operationPathMap f ∘ timeMap M r from rfl,
        LabeledGerm.map_comp, ← List.map_map, hr.spec.labeledGerms, range_timeMap, range_timeMap]
      rfl
    · rw [ht.spec.labeledGerms]
      exact fun _ hi => (Algebra.KoszulSign.mem_restrict.mp hi).1
  · intro x t
    rw [slice_pullTime (hr.smooth _)]
    exact d.out x _

lemma clips (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {l u} (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    PlacedAlong (f ∘ clipReparam l u) (clip a hl hu le).val
      (clip v (d.regular hf hl) (d.regular hf hu) le).val :=
  d.retime hf (flat_threeCuts hl hu le).admissibleReparametrization

lemma traces {a : Picture K M} {v : Picture K N} (d : PlacedAlong f a v)
    (hf : OperationFamily f) {j} (t : Traces j a) :
    Traces (fun u => applyUnary (f u) (j u)) v where
  pins := by rw [d.pins,t.pins,List.map_nil]
  slices u := frame_eq _ _ (j u) ((d.read hf _).trans (t.slices u)) (d.out ..)

end PlacedAlong

lemma regular_recover (a : Movie K x y) {z} (hz : CylinderMovie.RegularAt a.val z) :
    sweepField openUnitInterval (fun t => CylinderMovie.slice t a.val.field) z = a.val.field z :=
  sweepField_slice (a.admissible.phaseCompatible _ hz.avoid).regularFrame hz.lit

lemma PlacedAlong.field_unique (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {p' q' : DecoratedTangle c} {v' : Movie K p' q'}
    {x' y' : DecoratedTangle b} {a' : Movie K x' y'}
    (d' : PlacedAlong f a'.val v'.val) (he : a.val.field = a'.val.field) :
    v.val.field = v'.val.field := by
  have inside (z) :
      v.val.field (operationPathMap f z) = v'.val.field (operationPathMap f z) :=
    (gaugePull_cancel (g := operationPathGauge f) (hf.localDiffeo z).bij.2).mp
      (congrFun (d.field.trans (he.trans d'.field.symm)) _)
  have sl t : CylinderMovie.slice t v.val.field = CylinderMovie.slice t v'.val.field := by
    funext r
    by_cases h : r ∈ frameRange (f t)
    · obtain ⟨r, rfl⟩ := h
      exact gaugePull_mono (inside (r, t))
    exact (d.out x t h).trans (d'.out x t h).symm
  funext z
  by_cases h : z ∈ range (operationPathMap f)
  · obtain ⟨_, rfl⟩ := h
    exact inside _
  rw [mem_operationPathMap] at h
  rw [← regular_recover (z := z) v (d.regular_out h), ← regular_recover (z := z) v'
      (d'.regular_out h), funext sl]

lemma PlacedAlong.unique (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {p' q' : DecoratedTangle c} {v' : Movie K p' q'}
    (d' : PlacedAlong f a.val v'.val) :
    v.val = v'.val :=
  GermDiagram.ext (d.field_unique hf d' rfl) (d.pins.trans d'.pins.symm)

lemma PlacedAlong.send_reorderPins (d : PlacedAlong f a.val v.val) (hf : OperationFamily f)
    {p' q' : DecoratedTangle c} {v' : Movie K p' q'}
    {x' y' : DecoratedTangle b} {a' : Movie K x' y'}
    (d' : PlacedAlong f a'.val v'.val)
    {c} (he : SignedPermutation a.val c a'.val) :
    SignedPermutation v.val c v'.val := by
  refine ⟨d.field_unique hf d' he.1, ?_⟩
  rw [d.pins, d'.pins]
  exact SeparatingCut.SignedPerm.map _ _ he.2

lemma still_of_shots {a : Picture K M}
    (ha : Admissible h (ambientWeight b) a)
    {r : M.inside.X} {t}
    (he : (r, t) ∉ a.centers)
    (hs : ∀ᶠ u in 𝓝 t, CylinderMovie.slice u a.field r = x.field r) :
    a.field (r, t) = still x (r, t) := by
  have hn := (ha.phaseCompatible _ he).regularFrame
  have l : CylinderMovie.TransverseAt a.field (r, t) := by
    intro hz
    have h : (CylinderMovie.slice t a.field r).frame ≠ 0 := (supp_sliceFrame hn.surjective).mpr hz
    rw [hs.self_of_nhds] at h
    change Surjective (CylinderMovie.slice t a.field r).frame
    rw [hs.self_of_nhds]
    exact (x.compatible _).regularFrame.surjective h
  have R :
      sweepField openUnitInterval (fun u => CylinderMovie.slice u a.field) (r, t) =
        a.field (r, t) :=
    sweepField_slice hn l
  rw [← R, sweepField_static]
  · exact gaugePull_mono hs.self_of_nhds
  · change (CylinderMovie.slice t a.field r).frame ≠ 0 → ∀ᶠ u in 𝓝 t,
      (CylinderMovie.slice u a.field r).frame ≠ 0
    rw [hs.self_of_nhds]
    intro h
    exact hs.mono (fun _ e => by rw [e]; exact h)

lemma PlacedAlong.unaryPlaced {F : Unary b c} (d : PlacedAlong (fun _ => F) a.val v.val) :
    UnaryPlaced F a.val v.val where
  field := d.field
  pins := d.pins
  out x := by
    rintro ⟨q, t⟩ hq
    exact still_of_shots v.admissible (d.regular_out hq).avoid
      (.of_forall fun u => d.out x u hq)

/-- Reading at a time where the operation is constant as a germ. -/
lemma pullSlot_still {z : (CylinderMovie.cylinder M).X} {F : Unary b c}
    (he : ∀ᶠ t in 𝓝 z.2, f t = F)
    {p : Field (Ambient N)} (x : DecoratedTangle b)
    (hs : p (operationPathMap f z) = still (applyUnary F x) (operationPathMap f z)) :
    pullSlotField f p z = still x z := by
  refine (gaugePull_mono (g := operationPathGauge f) hs).trans ?_
  rw [← congrFun (look_still F (fun _ => x) ()) z]
  apply gaugePull_germ
  · exact (continuous_snd.continuousAt.eventually he).mono fun w e => by
      unfold operationPathMap; rw [e]; rfl
  · unfold operationPathGauge; rw [he.self_of_nhds]; rfl

abbrev pullTimeField (M : Manifold.Collars.CollaredPiece 2) (r : OpenUnit → OpenUnit) :=
  gaugePull (Ambient M) (B := Ambient M) (timeMap M r) 1

lemma OperationFamily.reparam_openUnit (hf : OperationFamily f) {r : OpenUnit → OpenUnit}
    (hr : ∀ t, SmoothAt openUnitInterval openUnitInterval r t) : OperationFamily (f ∘ r) :=
  InsertionFamilyOn.reparam (P := openUnitInterval) (Q := openUnitInterval) (r := r) hf
    ⟨mapsTo_univ .., fun _ _ => (hr _).smoothGermWithin⟩

lemma pullTimeField_pullSlot (hf : OperationFamily f) {r : OpenUnit → OpenUnit}
    (hr : ∀ t, SmoothAt openUnitInterval openUnitInterval r t) (p) :
    pullTimeField M r (pullSlotField f p) = pullSlotField (f ∘ r) (pullTimeField N r p) := by
  funext z
  unfold pullTimeField pullSlotField
  rw [gaugePull_comp (smooth_timeMap (hr _)) (hf.map_smooth _),
    gaugePull_comp ((hf.reparam_openUnit hr).map_smooth _) (smooth_timeMap (hr _)),
    show (1 : (CylinderMovie.cylinder N).X → Circle) ∘ operationPathMap (f ∘ r) = 1 from rfl,
    one_mul, mul_one]
  rfl

lemma PlacedAlong.in_timePullback
    {v' : Picture K N} {a' : Picture K M}
    {a : Picture K M} {v : Picture K N}
    (hf : OperationFamily f) {r} (d : PlacedAlong (f ∘ r) a v)
    (ha : TimePullback r a a') (hv : TimePullback r v v') (z) :
    pullSlotField f v'.field (timeMap M r z) = a'.field (timeMap M r z) := by
  rw [← gaugePull_cancel (g := 1) (LocalDiffeoAt.bij (pos_timeMap (ha.pos _)).regular).2]
  change pullTimeField M r _ z = _
  rw [pullTimeField_pullSlot hf ha.admissibleReparametrization.smooth, ha.field, pullTimeField,
      hv.field, pullSlotField, d.field]

theorem placeAlong_spliced
    {a g k : Picture K M} {v w z : Picture K N}
    (hf : OperationFamily f)
    (hm : ∀ᶠ t in 𝓝 midTime, f t = f midTime)
    (ha : Spliced a y g k) (hv : Spliced v (applyUnary (f midTime) y) w z)
    (lo : PlacedAlong (f ∘ lower) g w)
    (hi : PlacedAlong (f ∘ upper) a v) :
    PlacedAlong f k z where
  field := by
    funext ⟨r, t⟩
    rcases lt_trichotomy t midTime with h|h|h
    · obtain ⟨u, rfl⟩ := via_lower h
      exact lo.in_timePullback hf ha.timePullbackL hv.timePullbackL (r, u)
    · subst t
      rw [ha.seam]
      exact pullSlot_still hm _ (hv.seam _)
    · obtain ⟨u, rfl⟩ := via_upper h
      exact hi.in_timePullback hf ha.timePullbackU hv.timePullbackU (r, u)
  pins := by
    rw [hv.pins, ha.pins, lo.pins, hi.pins, List.map_append]
    simp only [List.map_map, ← LabeledGerm.map_comp]
    rfl
  out x t := by
    rcases lt_trichotomy t midTime with h|h|h
    · obtain ⟨u, rfl⟩ := via_lower h
      rw [hv.timePullbackL.slice_eq]
      exact lo.out x _
    · subst t
      intro r hr
      exact (gaugePull_mono (hv.seam r)).trans
        ((congrFun (still_slice _ _) r).trans (frame_out _ y x hr))
    · obtain ⟨u, rfl⟩ := via_upper h
      rw [hv.timePullbackU.slice_eq]
      exact hi.out x _

end

end OAI.Geometry.Skein.CylinderMovie
