import OAI.Geometry.Skein.CylinderMovie.TimeCuts

/-!
Signed time offsets describe the signs in concatenation of movie segments.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein SeparatingCut TangleCategory EnhancedSewing FramedFamily PhasedTangle
  Manifold.TransverseHeight BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {U W : Manifold.Collars.OrientedManifold 4} {L : W.X → LocalPhases}

namespace BallGerm

variable {a a' : GermDiagram K W} {f : U.X → W.X} {g : U.X → Circle} {b b' : GermDiagram K U}

abbrev ViaZ {K : BallOperations} {U : Manifold.Collars.OrientedManifold 4} :=
  SignedPerm (@LabeledGerm.gradeZ K U)

lemma Restriction.via (hb : Restriction f g a b) (hf : AdmissiblePullback (U := U) f a)
    (ha : Admissible h L a)
    {l c}
    (h : ViaZ (a.marked (range f)) (l.map (LabeledGerm.map W f)) c) :
    ViaZ b.labeledGerms l c := by
  rw [← hb.labeledGerms] at h
  refine Algebra.KoszulSign.signedPerm_of_map (f := LabeledGerm.map W f)
    (e := LabeledGerm.gradeZ) h ?_
  intro x hx y _ he
  let : Nonempty U.X := ⟨x.center⟩
  rw [← hf.left ha (hb.hit hx), he]
  exact hf.left ha (he ▸ hb.hit hx)

lemma Restriction.signedPermutation (hb : Restriction f g a b) (hb' : Restriction f g a' b')
    (hf : AdmissiblePullback (U := U) f a) (ha : Admissible h L a)
    (he : a.field = a'.field) {c} (h : ViaZ (a.marked (range f)) (a'.marked (range f)) c) :
    SignedPermutation b c b' := by
  rw [← hb'.labeledGerms] at h
  exact ⟨by rw [← hb.pull_mark, he, hb'.pull_mark], hb.via hf ha h⟩

theorem SignedPermutation.exists_via {c} (h : SignedPermutation a c a') (s) :
    ∃ d, ViaZ (a.marked s) (a'.marked s) d :=
  SignedPerm.of_perm _ (Algebra.KoszulSign.restrict_perm h.2.perm)

abbrev shuffleSign (a : GermDiagram K W) (s t : Set W.X) :=
  Algebra.KoszulSign.relativeSign LabeledGerm.gradeZ a.labeledGerms (LabeledGerm.center ⁻¹' s)
    (LabeledGerm.center ⁻¹' t)

theorem DiagramFamily.shuffleSign_eq {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {L : P.X → W.X → LocalPhases} {a : P.X → GermDiagram K W}
    (ha : DiagramFamily h P s L a) {v w : P.X → Set W.X}
    (hv : FixedCenters P s a v) (hw : FixedCenters P s a w)
    {p q} (hp : p ∈ s) (hq : q ∈ s) :
    shuffleSign (a p) (v p) (w p) = shuffleSign (a q) (v q) (w q) := by
  obtain ⟨l, hl⟩ := ha.chartsRepresent
  rw [shuffleSign, shuffleSign, hl.labeledGerms _ hp, hl.labeledGerms _ hq,
      Algebra.KoszulSign.relativeSign_map, Algebra.KoszulSign.relativeSign_map]
  have H {t} (ht : FixedCenters P s a t) (i) (hi : i ∈ l) :
      i.center p ∈ t p ↔ i.center q ∈ t q := by
    have e := ht _ (CylinderMovie.stud_tip (hl.coneFamily i hi))
      (fun z hz => ⟨i.labeledGerm z, by rw [hl.labeledGerms _ hz]; exact List.mem_map_of_mem hi, rfl⟩)
    exact ⟨e p hp q hq, e q hq p hp⟩
  exact Algebra.KoszulSign.relativeSign_congr (H hv) (H hw)

lemma Admissible.nodup (ha : Admissible h L a) : a.labeledGerms.Nodup := ha.distinctCenters.of_map _

end BallGerm

namespace CylinderMovie

variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
variable {l m u : OpenUnit}

def intervalSign (a : Picture K M) (l u : OpenUnit) :=
  shuffleSign a (below M l) (below M u)

lemma intervalSign_sq {a : Picture K M} : intervalSign a l u * intervalSign a l u = 1 :=
  Algebra.KoszulSign.relativeSign_sq

abbrev lowPins (a : Picture K M) (l) := a.marked (below M l)

lemma InitialSlice.lowPins {a : Movie K x y} (hl : InitialSlice a l) :
    lowPins a.val l = [] :=
  Algebra.KoszulSign.restrict_none fun i hi ht =>
    (hl.regular _ (le_of_lt ht)).no_tip ⟨i, hi, rfl⟩ rfl

lemma FinalSlice.lowPins {a : Movie K x y} (hu : FinalSlice a u) :
    lowPins a.val u = a.val.labeledGerms :=
  Algebra.KoszulSign.restrict_all fun i hi => lt_of_not_ge fun e => (hu.regular _ e).no_tip
    ⟨i, hi, rfl⟩ rfl

lemma InitialSlice.intervalSign {a : Movie K x y} (hl : InitialSlice a l) :
    intervalSign a.val l u = 1 :=
  Algebra.KoszulSign.unshuffle_none fun i hi ht => (hl.regular _ (le_of_lt ht)).no_tip
    ⟨i, (Algebra.KoszulSign.mem_restrict.mp hi).1, rfl⟩ rfl

lemma intervalSign_none {a : Picture K M} (h : ∀ z ∈ a.centers, z ∉ slab M l u) :
    intervalSign a l u = 1 := by
  refine Algebra.KoszulSign.unshuffle_all fun i hi => ?_
  obtain ⟨hi, ht⟩ := Algebra.KoszulSign.mem_restrict.mp hi
  exact lt_of_not_ge fun e => h _ ⟨i, hi, rfl⟩ ⟨e, le_of_lt ht⟩

theorem PictureFamily.intervalSign_eq {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)}
    (ha : PictureFamily P s a) (hs : IsPreconnected s) {l u : P.X → OpenUnit}
    (cl : ContinuousOn l s) (cu : ContinuousOn u s)
    (hl : ∀ p ∈ s, CylinderMovie.Regular (a p).val (l p)) (hu : ∀ p ∈ s,
        CylinderMovie.Regular (a p).val (u p))
    {p q} (hp : p ∈ s) (hq : q ∈ s) :
    intervalSign (a p).val (l p) (u p) = intervalSign (a q).val (l q) (u q) :=
  ha.regularFamily.shuffleSign_eq (stillDots_below hs cl hl) (stillDots_below hs cu hu) hp hq

abbrev pinsInInterval (a : Picture K M) (l u) :=
  a.marked (below M u \ below M l)

lemma slab_marked {a : Picture K M} (hu : CylinderMovie.Regular a u) :
    a.marked (slab M l u) = pinsInInterval a l u :=
  Algebra.KoszulSign.restrict_congr fun i hi => mem_slab hu ⟨i, hi, rfl⟩

lemma below_mono (hle : l ≤ u) :
    (LabeledGerm.center ⁻¹' below M l : Set (LabeledGerm K (CylinderMovie.cylinder M))) ⊆
      LabeledGerm.center ⁻¹' below M u :=
  fun _ ht => lt_of_lt_of_le ht hle

end CylinderMovie
namespace BallGerm.SignedPermutation

open CylinderMovie
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
  {c : ℂ}

theorem goodAt {a b : Picture K M} (h : SignedPermutation a c b) {z}
    (hg : CylinderMovie.RegularAt a z) :
    CylinderMovie.RegularAt b z :=
  ⟨h.centers ▸ hg.avoid, h.1 ▸ hg.lit⟩

theorem good {a b : Picture K M} (h : SignedPermutation a c b) {t}
    (hg : CylinderMovie.Regular a t) :
    CylinderMovie.Regular b t :=
  fun q => h.goodAt (hg q)

variable {a a' : Movie K x y} {l u : OpenUnit}

theorem snapshot_eq (h : SignedPermutation a.val c a'.val) (hg : CylinderMovie.Regular a.val l) :
    regularSlice a hg = regularSlice a' (h.good hg) :=
  DecoratedTangle.ext (by rw [regularSlice_field, regularSlice_field, h.1])

theorem clip_change (h : SignedPermutation a.val c a'.val)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (hle : l ≤ u)
    {d e}
    (hd : ViaZ (lowPins a.val l) (lowPins a'.val l) d)
    (he : ViaZ (lowPins a.val u) (lowPins a'.val u) e) :
    ∃ c',
      SignedPermutation (clip a hl hu hle).val c' (clip a' (h.good hl) (h.good hu) hle).val ∧
      intervalSign a.val l u * (c' * d) = e * intervalSign a'.val l u := by
  obtain ⟨c', hc⟩ := h.exists_via (below M u \ below M l)
  exact ⟨_, (clip_spec ..).signedPermutation (clip_spec ..)
    (flat_threeCuts hl hu hle).admissibleReparametrization.supported a.admissible h.1 (by
      rw [(flat_threeCuts hl hu hle).range, slab_marked hu, slab_marked (h.good hu)]; exact hc),
    Algebra.KoszulSign.relativeSign_change (below_mono hle) a.admissible.nodup he hc hd⟩

end BallGerm.SignedPermutation

namespace CylinderMovie
open scoped ContDiff
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
variable {l m u : OpenUnit}

theorem positive_time {f : OpenUnit → OpenUnit} {g : ℝ → ℝ}
    (cg : ContDiff ℝ ∞ g) (he : ∀ t : OpenUnit, (f t).val = g t.val)
    {t : OpenUnit} (d : 0 < deriv g t.val) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation f t := by
  have e : f = toInterior ∘ g ∘ Subtype.val :=
    funext fun t => Subtype.ext ((he t).trans (toInterior_val (he t ▸ (f t).property)).symm)
  rw [e]
  exact ((Manifold.Orientation.positive_pos_val.pointwise t).comp
    (Manifold.Orientation.positiveAt_real (.of_forall fun _ => cg.contDiffAt) d)).comp
      (toInterior_positive (show g t.val ∈ OpenUnit from (he t) ▸ (f t).property))

theorem pos_lower (t) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation lower t :=
  positive_time (g := fun x => x/2) (contDiff_id.div_const _) (fun _ => rfl)
    (by rw [((hasDerivAt_id' _).div_const _).deriv]; norm_num)

theorem pos_upper (t) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation upper t :=
  positive_time (g := fun x => (1+x)/2) ((contDiff_const.add contDiff_id).div_const _)
    (fun _ => rfl)
    (by rw [(((hasDerivAt_id' _).const_add 1).div_const _).deriv]; norm_num)

theorem pos_lowerMap (z : (CylinderMovie.cylinder M).X) :
    Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
      (CylinderMovie.cylinder M).orientation (lowerMap M) z :=
  pos_timeMap (pos_lower _)

theorem pos_upperMap (z : (CylinderMovie.cylinder M).X) :
    Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
      (CylinderMovie.cylinder M).orientation (upperMap M) z :=
  pos_timeMap (pos_upper _)

section
variable (hl : l ≤ m) (hu : m ≤ u)
include hl hu

lemma twoSpeedReparam_lower (t) : twoSpeedReparam l m u 1 (lower t) = clipReparam l m t := by
  apply Subtype.ext
  rw [twoSpeedReparam, twoSpeedTime_val hl hu, clipReparam_val hl, twoSpeedFunction,
    show (1+1)*(lower t).val = t.val by simp [lower]; ring,
    show transition (t.val - 1) = 0 from
      Real.smoothTransition.zero_of_nonpos (by linarith [t.property.2])]
  ring

lemma twoSpeedReparam_upper (t) : twoSpeedReparam l m u 1 (upper t) = clipReparam m u t := by
  apply Subtype.ext
  rw [twoSpeedReparam, twoSpeedTime_val hl hu, clipReparam_val hu, twoSpeedFunction,
    show (1+1)*(upper t).val = 1+t.val by simp [upper]; ring,
    show transition (1+t.val) = 1 from
      Real.smoothTransition.one_of_one_le (by linarith [t.property.1]),
    add_sub_cancel_left]
  ring

lemma twoSpeedReparam_mid : ∀ᶠ t in 𝓝 midTime, twoSpeedReparam l m u 1 t = m := by
  have h : ∀ᶠ t : OpenUnit in 𝓝 midTime, t.val ∈ Ioo (1/3) (2/3) :=
    continuous_subtype_val.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by norm_num [midTime]))
  filter_upwards [h] with t ht
  apply Subtype.ext
  rw [twoSpeedReparam, twoSpeedTime_val hl hu, twoSpeedFunction,
    show transition ((1+1)*t.val) = 1 from
      Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    show transition ((1+1)*t.val-1) = 0 from
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
  ring

end

lemma pinsInInterval_split (a : Movie K x y) (hl : l ≤ m) (hu : m ≤ u) :
    ViaZ (pinsInInterval a.val l u) (pinsInInterval a.val m u ++ pinsInInterval a.val l m)
      (intervalSign a.val l u * (intervalSign a.val m u * intervalSign a.val l m)) :=
  Algebra.KoszulSign.relativeSign_split a.admissible.nodup (below_mono hl) (below_mono hu)

lemma binaryClip_pins (a : Movie K x y) {p} (h : ThreeCuts a.val l m u p) :
    (binaryClip a h).val.labeledGerms.map (LabeledGerm.map _
        (timeMap M (twoSpeedReparam l m u p))) =
      pinsInInterval a.val l u := by
  rw [show (binaryClip a h).val = pullTime _ a.val from rfl,
    h.admissibleReparametrization.spec.labeledGerms, h.range, slab_marked h.high]

lemma clip_pins (a : Movie K x y) (hl : CylinderMovie.Regular a.val l)
    (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    (clip a hl hu le).val.labeledGerms.map (LabeledGerm.map _ (timeMap M (clipReparam l u))) =
      pinsInInterval a.val l u :=
  binaryClip_pins a (flat_threeCuts hl hu le)

theorem binaryClip_one [HasMovieOperations] (a : Movie K x y) (h : ThreeCuts a.val l m u 1) :
    SignedPermutation (binaryClip a h).val (intervalSign a.val l u *
        (intervalSign a.val m u * intervalSign a.val l m))
      (splice (clip a h.mid h.high h.mu) (clip a h.low h.mid h.lm)).val := by
  let L := clip a h.low h.mid h.lm
  let U := clip a h.mid h.high h.mu
  let F := timeMap M (twoSpeedReparam l m u 1)
  have el : F ∘ lowerMap M = timeMap M (clipReparam l m) :=
    funext fun z => Prod.ext rfl (twoSpeedReparam_lower h.lm h.mu _)
  have eu : F ∘ upperMap M = timeMap M (clipReparam m u) :=
    funext fun z => Prod.ext rfl (twoSpeedReparam_upper h.lm h.mu _)
  have v : ViaZ (binaryClip a h).val.labeledGerms (splice U L).val.labeledGerms
      (intervalSign a.val l u * (intervalSign a.val m u * intervalSign a.val l m)) := by
    refine h.admissibleReparametrization.spec.via h.admissibleReparametrization.supported
      a.admissible ?_
    rw [h.range, slab_marked h.high, (splice_spec ..).pins,
      List.map_append, List.map_map, List.map_map,
      ← LabeledGerm.map_comp, ← LabeledGerm.map_comp, el, eu, clip_pins, clip_pins]
    exact pinsInInterval_split a h.lm h.mu
  let B := restoreGerms (binaryClip a h) v.perm
  change SignedPermutation _ _ (splice U L).val
  have sf (z) : SmoothAt (CylinderMovie.Ambient M) (CylinderMovie.Ambient M) F z :=
    h.admissibleReparametrization.supported.smooth _
  rw [← eq_splice U L B]
  · exact ⟨rfl, v⟩
  · exact {
      lower := funext fun z =>
        (gaugePull_comp_one (LocalDiffeoAt.smoothAt (pos_lowerMap z).regular) (sf _) a.val.field).trans (by rw [el]; rfl)
      upper := funext fun z =>
        (gaugePull_comp_one (LocalDiffeoAt.smoothAt (pos_upperMap z).regular) (sf _) a.val.field).trans (by rw [eu]; rfl)
      seam := pullTime_flat (regularSlice_field a h.mid).symm (twoSpeedReparam_mid h.lm h.mu)
      pins := (splice_spec ..).pins }

structure TimePullback (f : OpenUnit → OpenUnit) (a k : Picture K M) : Prop where
  mono : StrictMono f
  pos (t) : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation Manifold.Orientation.openIntervalOrientation f t
  aff {l u : OpenUnit} : l ≤ u → ∀ t, f (clipReparam l u t) = clipReparam (f l) (f u) t
  field : gaugePull (CylinderMovie.Ambient M) (timeMap M f) 1 k.field = a.field
  pins : ∃ p q,
    k.labeledGerms = (p ++ a.labeledGerms.map (LabeledGerm.map _ (timeMap M f))) ++ q ∧
    (∀ i ∈ p, ∀ t, f t < i.center.2) ∧ (∀ i ∈ q, ∀ t, i.center.2 < f t)

namespace TimePullback

variable {f : OpenUnit → OpenUnit} {a k : Picture K M}

lemma pullback_eq (h : TimePullback f a k) : Restriction (timeMap M f) 1 k a := by
  obtain ⟨p, q, e, hp, hq⟩ := h.pins
  refine ⟨h.field, ?_⟩
  rw [GermDiagram.marked, e, Algebra.KoszulSign.restrict_append, Algebra.KoszulSign.restrict_append,
    Algebra.KoszulSign.restrict_none (l := p), Algebra.KoszulSign.restrict_none (l := q), List.nil_append, List.append_nil, Algebra.KoszulSign.restrict_all]
  · rintro _ hi
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨_, (LabeledGerm.center_map ..).symm⟩
  · rintro i hi ⟨z, hz⟩
    exact (hq i hi z.2).ne (congrArg Prod.snd hz.symm)
  · rintro i hi ⟨z, hz⟩
    exact (hp i hi z.2).ne (congrArg Prod.snd hz)

lemma intervalSign_eq (h : TimePullback f a k) :
    intervalSign k (f l) (f u) = intervalSign a l u := by
  obtain ⟨p, q, e, hp, hq⟩ := h.pins
  have E t i :
      i ∈ LabeledGerm.map (K := K) (CylinderMovie.cylinder M) (timeMap M f) ⁻¹'
          (LabeledGerm.center ⁻¹' below M (f t)) ↔ i ∈ LabeledGerm.center ⁻¹' below M t := by
    rw [mem_preimage, mem_preimage, LabeledGerm.center_map]; exact h.mono.lt_iff_lt
  unfold intervalSign shuffleSign Algebra.KoszulSign.relativeSign
  rw [e, Algebra.KoszulSign.restrict_append, Algebra.KoszulSign.restrict_append,
      Algebra.KoszulSign.restrict_none (l := p), List.nil_append,
    Algebra.KoszulSign.unshuffle_append_all, Algebra.KoszulSign.restrict_map, Algebra.KoszulSign.unshuffle_map]
  · exact Algebra.KoszulSign.relativeSign_congr (fun i _ => E l i) (fun i _ => E u i)
  · exact fun i hi => hq i (Algebra.KoszulSign.mem_restrict.mp hi).1 l
  · exact fun i hi => (hp i hi u).not_gt

lemma admissibleReparametrization (h : TimePullback f a k) : AdmissibleReparametrization f k :=
  ⟨fun t => LocalDiffeoAt.smoothAt (h.pos t).regular, h.mono.monotone, fun t => Or.inl (h.pos t)⟩

lemma slice_eq (h : TimePullback f a k) (t) :
    slice (f t) k.field = slice t a.field := by
  rw [← h.field]
  exact (slice_pullTime (h.admissibleReparametrization.smooth t)).symm

lemma still_iff (h : TimePullback f a k) (x : DecoratedTangle b) (q : M.inside.X) (t) :
    k.field (q, f t) = still x (q, f t) ↔ a.field (q, t) = still x (q, t) := by
  have ht := pos_timeMap (z := (q, t)) (h.pos t)
  have e : gaugePull (CylinderMovie.Ambient M) (timeMap M f) 1 (still x) (q, t) = still x (q, t) :=
    gaugePull_comp_one (LocalDiffeoAt.smoothAt ht.regular) smoothAt_fst x.field
  rw [← h.field, ← e]
  exact (gaugePull_cancel (g := 1) (LocalDiffeoAt.bij ht.regular).2).symm

variable {x' y' : DecoratedTangle b} {a : Movie K x y} {k : Movie K x' y'}

lemma regularAt (h : TimePullback f a.val k.val) {q t} :
    CylinderMovie.RegularAt k.val (q, f t) ↔ CylinderMovie.RegularAt a.val (q, t) := by
  have d := h.pullback_eq.centers h.admissibleReparametrization.supported (q, t)
  have s : (q, t) ∈ TangleCategory.support a.val.field.frame ↔ (q, f t) ∈ TangleCategory.support k.val.field.frame := by
    rw [← h.field]
    exact LocalDiffeoAt.supp_iff (pos_timeMap (h.pos t)).regular
  constructor
  · intro g
    exact ⟨mt d.mp g.avoid, fun hq => h.slice_eq _ ▸ g.lit (s.mp hq)⟩
  · intro g
    exact ⟨mt d.mpr g.avoid, fun hq => (h.slice_eq _).symm ▸ g.lit (s.mpr hq)⟩

lemma regular (h : TimePullback f a.val k.val) {t} (ht : CylinderMovie.Regular a.val t) :
    CylinderMovie.Regular k.val (f t) :=
  fun q => h.regularAt.mpr (ht q)

lemma regularSlice_eq (h : TimePullback f a.val k.val) {t} (ht : CylinderMovie.Regular a.val t) :
    regularSlice k (h.regular ht) = regularSlice a ht :=
  DecoratedTangle.ext (h.slice_eq t)

lemma clip_eq (h : TimePullback f a.val k.val) (hl : CylinderMovie.Regular a.val l)
    (hu : CylinderMovie.Regular a.val u)
    (le : l ≤ u) :
    (clip k (h.regular hl) (h.regular hu) (h.mono.monotone le)).val =
      (clip a hl hu le).val := by
  refine (flat_threeCuts (h.regular hl) (h.regular hu)
      (h.mono.monotone le)).admissibleReparametrization.supported.unique k.admissible
    (clip_spec ..) ?_
  have p := h.pullback_eq.comp h.admissibleReparametrization.supported (clip_spec a hl hu le)
    (flat_threeCuts hl hu le).admissibleReparametrization.supported.smooth
  rw [show timeMap M f ∘ timeMap M (clipReparam l u) =
      timeMap M (clipReparam (f l) (f u)) from funext fun _ => Prod.ext rfl (h.aff le _),
    mul_one] at p
  exact p

end TimePullback

lemma half_before (s) : lower s < midTime := by
  change s.val / 2 < 1/2
  linarith [s.property.2]

lemma half_after (s) : midTime < upper s := by
  change 1/2 < (1 + s.val)/2
  linarith [s.property.1]

lemma lower_mono : StrictMono lower := by
  intro x y e
  change x.val / 2 < y.val / 2
  exact (div_lt_div_iff_of_pos_right (by norm_num)).mpr e

lemma upper_mono : StrictMono upper := by
  intro x y e
  change (1+x.val) / 2 < (1+y.val) / 2
  linarith [show x.val < y.val from e]

lemma via_lower {s} (h : s < midTime) : ∃ t, lower t = s :=
  ⟨⟨2*s.val, by linarith [s.property.1], by linarith [show s.val < 1/2 from h]⟩,
    Subtype.ext (by dsimp [lower]; ring)⟩

lemma via_upper {s} (h : midTime < s) : ∃ t, upper t = s :=
  ⟨⟨2*s.val-1, by linarith [show 1/2 < s.val from h], by linarith [s.property.2]⟩,
    Subtype.ext (by dsimp [upper]; ring)⟩

variable {a g k : Picture K M}

lemma Spliced.timePullbackL (h : Spliced a y g k) : TimePullback TangleCategory.lower g k where
  mono := lower_mono
  pos := pos_lower
  aff {l u} le t := Subtype.ext (by
    rw [clipReparam_val (lower_mono.monotone le)]
    dsimp [TangleCategory.lower]; rw [clipReparam_val le]; ring)
  field := h.lower
  pins := by
    refine ⟨_,[], by rw [List.append_nil]; exact h.pins, ?_, by simp⟩
    intro i hi t
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rw [LabeledGerm.center_map]
    exact (half_before _).trans (half_after _)

lemma Spliced.timePullbackU (h : Spliced a y g k) : TimePullback TangleCategory.upper a k where
  mono := upper_mono
  pos := pos_upper
  aff {l u} le t := Subtype.ext (by
    rw [clipReparam_val (upper_mono.monotone le)]
    dsimp [TangleCategory.upper]; rw [clipReparam_val le]; ring)
  field := h.upper
  pins := by
    refine ⟨[], _, h.pins, by simp, ?_⟩
    intro i hi t
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rw [LabeledGerm.center_map]
    exact (half_before _).trans (half_after _)

structure Rest (a : Picture K M) (t : OpenUnit) (w : DecoratedTangle b) : Prop where
  regular : CylinderMovie.Regular a t
  still (q) : a.field (q, t) = still w (q, t)

lemma Spliced.seam_rest (h : Spliced a y g k) : Rest k midTime y := by
  refine ⟨fun q => ⟨?_, lit_of_still (h.seam q)⟩, h.seam⟩
  rintro ⟨i, hi, e⟩
  rw [h.pins, List.mem_append, List.mem_map, List.mem_map] at hi
  rcases hi with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · rw [LabeledGerm.center_map] at e
    exact (half_after _).ne' (congrArg Prod.snd e.symm)
  · rw [LabeledGerm.center_map] at e
    exact (half_before _).ne (congrArg Prod.snd e.symm)

variable {w : DecoratedTangle b}

lemma Rest.regularSlice_eq {a : Movie K x y} {t} (h : Rest a.val t w) :
    regularSlice a h.regular = w :=
  DecoratedTangle.ext (funext fun q => (gaugePull_mono (h.still q)).trans
    (congrFun (still_slice w _) q))

lemma InitialSlice.rest {a : Movie K x y} (h : InitialSlice a u) (hle : l ≤ u) :
    Rest a.val l x :=
  ⟨h.regular _ hle, h.still _ hle⟩

lemma FinalSlice.rest {a : Movie K x y} (h : FinalSlice a l) (hle : l ≤ u) :
    Rest a.val u y :=
  ⟨h.regular _ hle, h.still _ hle⟩

lemma TimePullback.rest {x' y' : DecoratedTangle b} {a : Movie K x y} {k : Movie K x' y'}
    {f} (h : TimePullback f a.val k.val) {t} (hr : Rest a.val t w) :
    Rest k.val (f t) w :=
  ⟨h.regular hr.regular, fun q => (h.still_iff ..).mpr (hr.still q)⟩

variable {z : DecoratedTangle b} {a : Movie K y z} {g : Movie K x y} {k : Movie K x z}

lemma Spliced.middle (h : Spliced a.val y g.val k.val)
    (hl : FinalSlice g l) (hu : InitialSlice a u) :
    ∀ t ∈ Icc (TangleCategory.lower l) (TangleCategory.upper u), Rest k.val t y := by
  intro t ht
  rcases lt_trichotomy t midTime with e|e|e
  · obtain ⟨v, rfl⟩ := via_lower e
    exact h.timePullbackL.rest (hl.rest (lower_mono.le_iff_le.mp ht.1))
  · rw [e]; exact h.seam_rest
  · obtain ⟨v, rfl⟩ := via_upper e
    exact h.timePullbackU.rest (hu.rest (upper_mono.le_iff_le.mp ht.2))

lemma Spliced.initialSlice (h : Spliced a.val y g.val k.val)
    (hl : InitialSlice g l) : InitialSlice k (TangleCategory.lower l) := by
  have r t (ht : t ≤ TangleCategory.lower l) : Rest k.val t x := by
    obtain ⟨v, rfl⟩ := via_lower (ht.trans_lt (half_before _))
    exact h.timePullbackL.rest (hl.rest (lower_mono.le_iff_le.mp ht))
  exact ⟨fun t ht => (r t ht).regular, fun t ht => (r t ht).still⟩

lemma Spliced.finalSlice (h : Spliced a.val y g.val k.val)
    (hu : FinalSlice a u) : FinalSlice k (TangleCategory.upper u) := by
  have r t (ht : TangleCategory.upper u ≤ t) : Rest k.val t z := by
    obtain ⟨v, rfl⟩ := via_upper ((half_after _).trans_le ht)
    exact h.timePullbackU.rest (hu.rest (upper_mono.le_iff_le.mp ht))
  exact ⟨fun t ht => (r t ht).regular, fun t ht => (r t ht).still⟩

end CylinderMovie

end

end OAI.Geometry.Skein
