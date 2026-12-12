import OAI.Geometry.Skein.CylinderMovie.Splicing

/-!
Time changes and insertion of resting ends establish associativity and unit laws for movie
composition up to motion.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein EnhancedSewing PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2}
  {b b' : Background h M}
variable {x y x' y' : DecoratedTangle b}

def castEnds (a : Movie K x y) (f : x = x') (g : y = y') : Movie K x' y' :=
  ⟨a.val, by cases f; cases g; exact a.property⟩

/-- Move a signature. -/
def retag (e : b = b') (a : Movie K x y) : Movie K (x.retag e) (y.retag e) :=
  ⟨a.val, by cases e; exact a.property⟩

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight
  BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
variable {l m u : OpenUnit}

attribute [local instance] startFilter_neBot endFilter_neBot

lemma InitialSlice.mono {a : Movie K x y} (h : InitialSlice a u) (hle : l ≤ u) : InitialSlice a l :=
  ⟨fun _ e => h.regular _ (e.trans hle), fun _ e => h.still _ (e.trans hle)⟩

lemma FinalSlice.mono {a : Movie K x y} (h : FinalSlice a l) (hle : l ≤ u) : FinalSlice a u :=
  ⟨fun _ e => h.regular _ (hle.trans e), fun _ e => h.still _ (hle.trans e)⟩

lemma initialSlice_often (a : Movie K x y) : ∀ᶠ t in startFilter, InitialSlice a t :=
  ((PictureFamily.const (P := R) a).first (s := {0}) isCompact_singleton).mono fun _ h => h 0 rfl

lemma finalSlice_often (a : Movie K x y) : ∀ᶠ t in endFilter, FinalSlice a t :=
  ((PictureFamily.const (P := R) a).last (s := {0}) isCompact_singleton).mono fun _ h => h 0 rfl

/-- Retiming compatible with a movie and its ends. -/
structure EndReparametrization (f : OpenUnit → OpenUnit) (a : Movie K x y) :
    Prop extends AdmissibleReparametrization f a.val where
  low : ∀ᶠ t in startFilter, InitialSlice a (f t)
  high : ∀ᶠ t in endFilter, FinalSlice a (f t)

lemma endReparametrization_id (a : Movie K x y) : EndReparametrization id a :=
  ⟨⟨fun _ => smoothAt_id, monotone_id, fun t => Or.inl
        ((Manifold.Orientation.PreservesOrientation.identity _).pointwise t)⟩,
    initialSlice_often a, finalSlice_often a⟩

variable {f : OpenUnit → OpenUnit} {a : Movie K x y}

lemma EndReparametrization.hits (h : EndReparametrization f a) {t}
    (ht : ¬CylinderMovie.Regular a.val t) :
    t ∈ range f := by
  obtain ⟨l, hl⟩ := h.low.exists
  obtain ⟨u, hu⟩ := h.high.exists
  have hl : f l < t := lt_of_not_ge fun e => ht (hl.regular _ e)
  have hu : t < f u := lt_of_not_ge fun e => ht (hu.regular _ e)
  let : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨s, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ l) (mem_univ u)
    (fun z _ => (h.smooth z).continuous.continuousWithinAt)
    ⟨hl.le, hu.le⟩
  exact ⟨s, e⟩

lemma EndReparametrization.hits_dot (h : EndReparametrization f a) {z} (hz : z ∈ a.val.centers) :
    z ∈ range (timeMap M f) := by
  rw [range_timeMap]
  exact h.hits (fun g => (g z.1).avoid hz)

def reparametrize (a : Movie K x y) (h : EndReparametrization f a) : Movie K x y :=
  ⟨pullTime f a.val, h.toAdmissibleReparametrization.admissible,
    h.low.mono (fun t ht q => pullTime_still (h.smooth t) (ht.still _ le_rfl q)),
    h.high.mono (fun t ht q => pullTime_still (h.smooth t) (ht.still _ le_rfl q)),
    a.endCondition.off.mono (fun _ hq t => pullTime_still (h.smooth t) (hq _))⟩

lemma EndReparametrization.pins (h : EndReparametrization f a) :
    (pullTime f a.val).labeledGerms.map (LabeledGerm.map _ (timeMap M f)) = a.val.labeledGerms := by
  rw [h.toAdmissibleReparametrization.spec.labeledGerms]
  exact Algebra.KoszulSign.restrict_all fun i hi => h.hits_dot ⟨i, hi, rfl⟩

lemma pullTime_id (a : Movie K x y) : pullTime id a.val = a.val := by
  refine GermDiagram.ext (gaugePull_id _) ?_
  have e := (endReparametrization_id a).pins
  rwa [show timeMap M id = id from rfl, LabeledGerm.map_id, List.map_id] at e

section
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {b : P.X → Background h M}
  {x y : ∀ p, DecoratedTangle (b p)} {a a' : ∀ p, Movie K (x p) (y p)}
  {f : P.X → OpenUnit → OpenUnit}

theorem PictureFamily.endReparametrization (ha : PictureFamily P s a)
    (ht : ∀ p ∈ s, AdmissibleReparametrization (f p) (a p).val)
    (hf : ∀ z : P.X × OpenUnit, z.1 ∈ s →
      SmoothGermWithin (P.prod openUnitInterval) openUnitInterval (uncurry f) (Prod.fst ⁻¹' s) z)
    (hl : ∀ᶠ t in startFilter, ∀ p ∈ s, InitialSlice (a p) (f p t))
    (hu : ∀ᶠ t in endFilter, ∀ p ∈ s, FinalSlice (a p) (f p t))
    (he : ∀ p ∈ s, (a' p).val = pullTime (f p) (a p).val) :
    PictureFamily P s a' := by
  refine ha.reparametrizeTime ht hf ?_ he ha.start ha.finish ?_ ?_
  · intro g _ d _ _ q hq _
    have h : EndReparametrization (f q) (a q) :=
      ⟨ht q hq, hl.mono (fun _ h => h q hq), hu.mono (fun _ h => h q hq)⟩
    exact h.hits_dot (d q hq)
  · filter_upwards [hl] with t h p hp z
    rw [he p hp]
    exact pullTime_still ((ht p hp).smooth t) ((h p hp).still _ le_rfl _)
  · filter_upwards [hu] with t h p hp z
    rw [he p hp]
    exact pullTime_still ((ht p hp).smooth t) ((h p hp).still _ le_rfl _)

end

lemma toInterior_cancel (t : OpenUnit) : toInterior t.val = t :=
  Subtype.ext (toInterior_val t.property)

lemma positive_time_rate {t : OpenUnit} (hf : SmoothAt openUnitInterval openUnitInterval f t)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ u, t < u → c * (u.val - t.val) ≤ (f u).val - (f t).val) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation f t := by
  let g : ℝ → ℝ := Subtype.val ∘ f ∘ toInterior
  have cg : SmoothAt R R g t.val :=
    (pos_localDiffeo _).smoothAt.comp
      ((by rw [toInterior_cancel]; exact hf : SmoothAt OAI.Geometry.Manifold.Gluing.openUnitInterval OAI.Geometry.Manifold.Gluing.openUnitInterval f (toInterior t.val)).comp
        (toInterior_smooth t.property))
  have cg := (smoothAt_self_iff ..).mp cg
  have eg u : g u.val = (f u).val := by simp [g,toInterior_cancel]
  have hg : c ≤ deriv g t.val := by
    refine ge_of_tendsto
      (((cg.self_of_nhds.differentiableAt (by simp)).hasDerivAt.tendsto_slope).mono_left
        (nhdsGT_le_nhdsNE _)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds t.property),
      self_mem_nhdsWithin] with s hs ht
    let u : OpenUnit := ⟨s, hs⟩
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht), eg t,
      show g s = (f u).val from eg u]
    exact h u ht
  rw [show f = toInterior ∘ g ∘ Subtype.val from
    funext (fun t => by simp [eg,toInterior_cancel])]
  exact ((Manifold.Orientation.positive_pos_val.pointwise t).comp
      (Manifold.Orientation.positiveAt_real cg (hc.trans_le hg))).comp
    (toInterior_positive (show g t.val ∈ OpenUnit by rw [eg]; exact (f _).property))

def lerpTime (p : ℝ) (t u : OpenUnit) := toInterior ((1-p)*t.val + p*u.val)

variable {p : ℝ}

lemma fuse_mem (hp : p ∈ unitIntervalSet) (t u : OpenUnit) :
    (1-p)*t.val + p*u.val ∈ OpenUnit :=
  (convex_Ioo ..) t.property u.property (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel ..)

lemma fuse_val (hp : p ∈ unitIntervalSet) (t u : OpenUnit) :
    (lerpTime p t u).val = (1-p)*t.val + p*u.val :=
  toInterior_val (fuse_mem hp t u)

lemma fuse_between (hp : p ∈ unitIntervalSet) (t u : OpenUnit) :
    lerpTime p t u ∈ uIcc t u := by
  have h := (convex_uIcc t.val u.val) left_mem_uIcc right_mem_uIcc
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel ..)
  rw [smul_eq_mul, smul_eq_mul, ← fuse_val hp] at h
  exact h

lemma fuse_zero (t u) : lerpTime 0 t u = t := by simp [lerpTime, toInterior_cancel]

lemma fuse_one (t u) : lerpTime 1 t u = u := by simp [lerpTime, toInterior_cancel]

lemma fuse_smooth {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {p : P.X → ℝ} {t u : P.X → OpenUnit} {z} (hz : z ∈ s)
    (cp : SmoothGermWithin P R p s z) (hp : p z ∈ unitIntervalSet)
    (ct : SmoothGermWithin P openUnitInterval t s z) (cu : SmoothGermWithin P openUnitInterval u s
        z) :
    SmoothGermWithin P openUnitInterval (fun x => lerpTime (p x) (t x) (u x)) s z := by
  have k : SmoothGermWithin P R (fun _ => (1 : ℝ)) s z := (smoothAt_const _).smoothGermWithin
  exact (toInterior_smooth (fuse_mem hp _ _)).compOn
    (((k.sub cp).mul ((pos_localDiffeo _).smoothAt.compOn ct hz)).add
      (cp.mul ((pos_localDiffeo _).smoothAt.compOn cu hz))) hz

lemma AdmissibleReparametrization.fuse {a : Picture K M} (h : AdmissibleReparametrization f a)
    (hp : p ∈ unitIntervalSet) :
    AdmissibleReparametrization (fun t => lerpTime p t (f t)) a := by
  rcases eq_or_lt_of_le hp.2 with e|he
  · subst p; simpa only [fuse_one]
  have h1 := sub_pos.mpr he
  have c t : SmoothAt openUnitInterval openUnitInterval (fun t => lerpTime p t (f t)) t :=
    (fuse_smooth (mem_univ t) (smoothAt_const _).smoothGermWithin hp
      smoothAt_id.smoothGermWithin (h.smooth _).smoothGermWithin).smoothAt univ_mem
  refine ⟨c, fun t u e => ?_, fun t => Or.inl (positive_time_rate (c t) h1 ?_)⟩
  · rw [Subtype.mk_le_mk, fuse_val hp, fuse_val hp]
    exact add_le_add (mul_le_mul_of_nonneg_left e h1.le)
      (mul_le_mul_of_nonneg_left (h.mono e) hp.1)
  · intro u e
    rw [fuse_val hp, fuse_val hp, mul_sub]
    have k := mul_le_mul_of_nonneg_left
      (show (f t).val ≤ (f u).val from h.mono e.le) hp.1
    linarith

lemma InitialSlice.fuse {t u} (ht : InitialSlice a t) (hu : InitialSlice a u)
    (hp : p ∈ unitIntervalSet) :
    InitialSlice a (lerpTime p t u) :=
  (le_max_iff.mp (fuse_between hp t u).2).elim ht.mono hu.mono

lemma FinalSlice.fuse {t u} (ht : FinalSlice a t) (hu : FinalSlice a u) (hp : p ∈ unitIntervalSet) :
    FinalSlice a (lerpTime p t u) :=
  (min_le_iff.mp (fuse_between hp t u).1).elim ht.mono hu.mono

lemma EndReparametrization.fuse (h : EndReparametrization f a) (hp : p ∈ unitIntervalSet) :
    EndReparametrization (fun t => lerpTime p t (f t)) a :=
  ⟨h.toAdmissibleReparametrization.fuse hp,
    ((initialSlice_often a).and h.low).mono (fun _ e => e.1.fuse e.2 hp),
    ((finalSlice_often a).and h.high).mono (fun _ e => e.1.fuse e.2 hp)⟩

lemma transition_span (p) : transition p ∈ unitIntervalSet := ⟨transition_nonneg _, transition_le _⟩

theorem EndReparametrization.motion (d : EndReparametrization f a) :
    Motion h (ambientWeight b) a.val (pullTime f a.val) := by
  let g p t := lerpTime (transition p) t (f t)
  have hd p : EndReparametrization (g p) a := d.fuse (transition_span _)
  have hr : PictureFamily R unitIntervalSet (fun p => reparametrize a (hd p)) := by
    refine (PictureFamily.const a).endReparametrization
      (fun p _ => (hd p).toAdmissibleReparametrization) ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro z hz
      exact fuse_smooth (P := R.prod openUnitInterval) hz
        (((smoothAt_of_global (A := R) (B := R) transition_cd.contMDiff _).comp smoothAt_fst).smoothGermWithin)
        (transition_span _) smoothAt_snd.smoothGermWithin ((d.smooth _).comp smoothAt_snd).smoothGermWithin
    · exact ((initialSlice_often a).and d.low).mono
        (fun _ e _ _ => e.1.fuse e.2 (transition_span _))
    · exact ((finalSlice_often a).and d.high).mono
        (fun _ e _ _ => e.1.fuse e.2 (transition_span _))
  have m : Motion h (ambientWeight b) (pullTime (g 0) a.val) (pullTime (g 1) a.val) :=
    hr.motion
  rwa [show g 0 = id from funext (by simp [g, transition_zero, fuse_zero]),
    show g 1 = f from funext (by simp [g,transition_one,fuse_one]), pullTime_id] at m

lemma endReparametrization_clip (hl : InitialSlice a l) (hu : FinalSlice a u) (le : l ≤ u) :
    EndReparametrization (clipReparam l u) a := by
  have h := flat_threeCuts (hl.regular _ le_rfl) (hu.regular _ le_rfl) le
  refine ⟨h.admissibleReparametrization, startFilter_bound.mono (fun t ht => ?_),
      endFilter_bound.mono (fun t ht => ?_)⟩
  · rw [clipReparam, twoSpeedReparam, twoSpeedTime_start _ _ _ h.span ht.le]; exact hl
  · rw [clipReparam, twoSpeedReparam, twoSpeedTime_finish _ _ _ h.span ht.le]; exact hu

theorem motion_clip (hl : InitialSlice a l) (hu : FinalSlice a u) (le : l ≤ u) :
    Motion h (ambientWeight b) a.val
      (clip a (hl.regular _ le_rfl) (hu.regular _ le_rfl) le).val :=
  (endReparametrization_clip hl hu le).motion

lemma ThreeCuts.vary {a : Picture K M} (h : ThreeCuts a l m u p) {q} (hq : q ∈ unitIntervalSet) :
    ThreeCuts a l m u q :=
  ⟨h.lm, h.mu, hq, h.low, h.mid, h.high⟩

lemma timed_const {k : ℕ} {P : OpenManifold k} {s : Set P.X} (t : OpenUnit) :
    Timed P s (fun _ => t) :=
  fun _ _ => (smoothAt_const _).smoothGermWithin

theorem motion_binaryClip (a : Movie K x y) (ht : ThreeCuts a.val l m u 1) :
    Motion h (ambientWeight b)
      (clip a ht.low ht.high (ht.lm.trans ht.mu)).val (binaryClip a ht).val := by
  let v : ℝ → Movie K (regularSlice a ht.low) (regularSlice a ht.high) :=
    fun t => binaryClip a (ht.vary (transition_span t))
  have hv : PictureFamily R unitIntervalSet v :=
    (PictureFamily.const a).binary (show IsPreconnected unitIntervalSet from isPreconnected_Icc)
      (timed_const _) (timed_const _) (timed_const _) transition_change.smooth
      (fun t _ => ht.vary (transition_span t)) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)
  have e0 := ht.vary (show (0 : ℝ) ∈ unitIntervalSet from ⟨le_rfl, zero_le_one⟩)
  rw [← binaryClip_zero a e0]
  change Motion _ _ (pullTime (twoSpeedReparam _ _ _ 0) _) (pullTime (twoSpeedReparam _ _ _ 1) _)
  rw [← transition_zero, ← transition_one]
  exact PictureFamily.motion (a := v) hv

lemma pinsInInterval_nil {a : Picture K M} (h : ∀ z ∈ a.centers, z ∉ slab M l u) :
    pinsInInterval a l u = [] :=
  Algebra.KoszulSign.restrict_none fun i hi e => h _ ⟨i, hi, rfl⟩ ⟨le_of_not_gt e.2, le_of_lt e.1⟩

lemma clip_pins_nil (a : Movie K x y)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u)
    (h : ∀ z ∈ a.val.centers, z ∉ slab M l u) :
    (clip a hl hu le).val.labeledGerms = [] :=
  List.map_eq_nil_iff.mp ((clip_pins ..).trans (pinsInInterval_nil h))

lemma motion_split_ordered [HasMovieOperations] (a : Movie K x y)
    (hl : CylinderMovie.Regular a.val l) (hm : CylinderMovie.Regular a.val m)
      (hu : CylinderMovie.Regular a.val u)
    (lm : l ≤ m) (mu : m ≤ u)
    (he : pinsInInterval a.val l u = pinsInInterval a.val m u ++ pinsInInterval a.val l m) :
    Motion h (ambientWeight b) (clip a hl hu (lm.trans mu)).val
      (splice (clip a hm hu mu) (clip a hl hm lm)).val := by
  have h : ThreeCuts a.val l m u 1 := ⟨lm, mu, ⟨zero_le_one, le_rfl⟩, hl, hm, hu⟩
  let S := splice (clip a hm hu mu) (clip a hl hm lm)
  suffices S.val = (binaryClip a h).val by
    rw [this]
    exact motion_binaryClip a h
  let F := timeMap M (twoSpeedReparam l m u 1)
  have el : F ∘ lowerMap M = timeMap M (clipReparam l m) :=
    funext fun z => Prod.ext rfl (twoSpeedReparam_lower lm mu _)
  have eu : F ∘ upperMap M = timeMap M (clipReparam m u) :=
    funext fun z => Prod.ext rfl (twoSpeedReparam_upper lm mu _)
  refine GermDiagram.ext (binaryClip_one a h).1.symm
    (Eq.symm (h.admissibleReparametrization.supported.list_inj a.admissible ?_ ?_))
  · unfold S
    rw [binaryClip_pins, he, (splice_spec ..).pins, List.map_append, List.map_map, List.map_map,
      ← LabeledGerm.map_comp, ← LabeledGerm.map_comp, el, eu, clip_pins, clip_pins]
  · rw [binaryClip_pins]
    exact fun _ hi => (Algebra.KoszulSign.mem_restrict.mp hi).1

lemma motion_split [HasMovieOperations] (a : Movie K x y)
    (hl : CylinderMovie.Regular a.val l) (hm : CylinderMovie.Regular a.val m)
      (hu : CylinderMovie.Regular a.val u)
    (lm : l ≤ m) (mu : m ≤ u)
    (he : (∀ z ∈ a.val.centers, z ∉ slab M l m) ∨ (∀ z ∈ a.val.centers, z ∉ slab M m u)) :
    Motion h (ambientWeight b) (clip a hl hu (lm.trans mu)).val
      (splice (clip a hm hu mu) (clip a hl hm lm)).val := by
  refine motion_split_ordered _ _ _ _ _ _ ?_
  rcases he with e|e
  · rw [pinsInInterval_nil e, List.append_nil]
    refine Algebra.KoszulSign.restrict_congr fun i hi => and_congr_right' ?_
    exact ⟨fun h k => e _ ⟨i, hi, rfl⟩ ⟨le_of_not_gt h, le_of_lt k⟩,
      fun h k => h (lt_of_lt_of_le k lm)⟩
  · rw [pinsInInterval_nil e, List.nil_append]
    refine Algebra.KoszulSign.restrict_congr fun i hi => and_congr_left' ?_
    exact ⟨fun h => lt_of_not_ge fun k => e _ ⟨i, hi, rfl⟩ ⟨k, le_of_lt h⟩,
      fun h => lt_of_lt_of_le h mu⟩

end

end OAI.Geometry.Skein.CylinderMovie

/-! ## Composition laws up to motion -/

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

/-- Comparison of movies with the same ends. -/
abbrev Isotopic (a b' : Movie K x y) : Prop :=
  Motion h (ambientWeight b) a.val b'.val

lemma Isotopic.refl (a : Movie K x y) : Isotopic a a :=
  Motion.refl a.admissible

lemma Isotopic.trans {a b c : Movie K x y} (m : Isotopic a b) (n : Isotopic b c) :
    Isotopic a c :=
  Motion.trans m n

lemma Isotopic.symm {a b : Movie K x y} (m : Isotopic a b) : Isotopic b a :=
  Motion.symm m

lemma Isotopic.class_eq {a b' : Movie K x y} (m : Isotopic a b') :
    classOf a = classOf b' :=
  classOf_respectsRelations.motion m

lemma TimePullback.isotopic {f : OpenUnit → OpenUnit} {a k : Movie K x y}
    (s : TimePullback f a.val k.val)
    (lo : ∀ t ∉ range f, ∀ u, t ≤ f u → Rest k.val t x)
    (hi : ∀ t ∉ range f, ∀ u, f u ≤ t → Rest k.val t y) :
    Isotopic k a := by
  have l : ∀ᶠ u in startFilter, InitialSlice k (f u) := by
    filter_upwards [initialSlice_often a] with u hu
    have h t (ht : t ≤ f u) : Rest k.val t x := by
      by_cases e : t ∈ range f
      · obtain ⟨t, rfl⟩ := e
        exact s.rest (hu.rest (s.mono.le_iff_le.mp ht))
      exact lo t e u ht
    exact ⟨fun t ht => (h t ht).regular, fun t ht => (h t ht).still⟩
  have r : ∀ᶠ u in endFilter, FinalSlice k (f u) := by
    filter_upwards [finalSlice_often a] with u hu
    have h t (ht : f u ≤ t) : Rest k.val t y := by
      by_cases e : t ∈ range f
      · obtain ⟨t, rfl⟩ := e
        exact s.rest (hu.rest (s.mono.le_iff_le.mp ht))
      exact hi t e u ht
    exact ⟨fun t ht => (h t ht).regular, fun t ht => (h t ht).still⟩
  have d : EndReparametrization f k := ⟨s.admissibleReparametrization, l, r⟩
  unfold Isotopic
  rw [← s.admissibleReparametrization.supported.unique k.admissible
      s.admissibleReparametrization.spec s.pullback_eq]
  exact d.motion

variable [HasMovieOperations]

lemma rest_idle (K : BallOperations) (x : DecoratedTangle b) (t : OpenUnit) :
    Rest (idle K x).val t x :=
  ⟨fun _ => ⟨by change _ ∉ centers []; rw [centers_nil]; exact notMem_empty _,
      lit_of_still (x := x) rfl⟩, fun _ => rfl⟩

lemma idle_splice (a : Movie K x y) :
    Isotopic (splice (idle K y) a) a := by
  have s := splice_spec (idle K y) a
  refine s.timePullbackL.isotopic (fun t h u ht => (h
        (via_lower (ht.trans_lt (half_before u)))).elim)
    (fun t h _ _ => ?_)
  rcases tri_mid t with e|rfl|⟨t,rfl⟩
  · exact (h e).elim
  · exact s.seam_rest
  exact s.timePullbackU.rest (rest_idle ..)

lemma splice_idle (a : Movie K x y) :
    Isotopic (splice a (idle K x)) a := by
  have s := splice_spec a (idle K x)
  refine s.timePullbackU.isotopic (fun t h _ _ => ?_)
    (fun t h u ht => (h (via_upper ((half_after u).trans_le ht))).elim)
  rcases tri_mid t with ⟨t,rfl⟩|rfl|e
  · exact s.timePullbackL.rest (rest_idle ..)
  · exact s.seam_rest
  exact (h e).elim

lemma Isotopic.splice {a a' : Movie K y z} {g g' : Movie K x y}
    (ma : Isotopic a a') (mg : Isotopic g g') :
    Isotopic (splice a g) (splice a' g') :=
  ((splice_laysL z g).motion ma).trans ((splice_laysR a' x).motion mg)

lemma Isotopic.placeUnary (F : Unary b c) {a a' : Movie K x y}
    (ma : Isotopic a a') : Isotopic (placeUnary F a) (placeUnary F a') :=
  (placeUnary_lays F K x y).motion ma

lemma Isotopic.placeBinary (F : Insertion e c) {p q : DecoratedTangle (e false)}
    {u v : DecoratedTangle (e true)}
    {a a' : Movie K p q} {g g' : Movie K u v}
    (ma : Isotopic a a') (mg : Isotopic g g') :
    Isotopic (placeBinary F a g) (placeBinary F a' g') :=
  ((placeBinary_laysL F p q g).motion ma).trans ((placeBinary_laysR F a' u v).motion mg)

namespace FourSlots

section
omit [HasMovieOperations]

def core (t : OpenUnit) : OpenUnit :=
  ⟨(1/2+t.val)/2, by constructor <;> linarith [t.property.1, t.property.2]⟩

lemma core_pos (t) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation core t :=
  positive_time (g := fun x => (1/2+x)/2) ((contDiff_const.add contDiff_id).div_const _)
    (fun _ => rfl)
    (by rw [(((hasDerivAt_id' _).const_add (1/2)).div_const _).deriv]; norm_num)

lemma core_inj : Injective core := by
  intro t u h
  injection h with e
  exact Subtype.ext (by linarith)

def corePlace (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder M) :=
  ⟨timeMap M core, Manifold.Orientation.positive_of fun _ => pos_timeMap (core_pos _),
    fun _ _ h => Prod.ext (by have e := congrArg Prod.fst h; exact e)
      (core_inj (congrArg Prod.snd h))⟩

lemma core_low (t) : core (lower t) = lower (upper t) :=
  Subtype.ext (show (1/2+t.val/2)/2 = (1+t.val)/2/2 by ring)

lemma core_high (t) : core (upper t) = upper (lower t) :=
  Subtype.ext (show (1/2+(1+t.val)/2)/2 = (1+t.val/2)/2 by ring)

lemma core_mid : core midTime = midTime :=
  Subtype.ext (show ((1 : ℝ)/2+1/2)/2 = 1/2 by ring)

lemma core_L : timeMap M core ∘ lowerMap M = lowerMap M ∘ upperMap M :=
  funext fun _ => Prod.ext rfl (core_low _)

lemma core_H : timeMap M core ∘ upperMap M = upperMap M ∘ lowerMap M :=
  funext fun _ => Prod.ext rfl (core_high _)

lemma through {p : Field (Ambient M)}
    {f g h : (CylinderMovie.cylinder M).X → (CylinderMovie.cylinder M).X}
    (ef : timeMap M core ∘ f = h ∘ g)
    (sf : ∀ z, Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
        (CylinderMovie.cylinder M).orientation f z)
    (sg : ∀ z, Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
        (CylinderMovie.cylinder M).orientation g z)
    (sh : ∀ z, Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
        (CylinderMovie.cylinder M).orientation h z) :
    gaugePull (Ambient M) f 1 (pullTimeField M core p) =
      gaugePull (Ambient M) g 1 (gaugePull (Ambient M) h 1 p) := by
  funext z
  rw [pullTimeField,
    gaugePull_comp_one (LocalDiffeoAt.smoothAt (sf z).regular) (LocalDiffeoAt.smoothAt (pos_timeMap (core_pos _)).regular),
    gaugePull_comp_one (LocalDiffeoAt.smoothAt (sg z).regular) (LocalDiffeoAt.smoothAt (sh _).regular), ef]

end

variable {v z' : DecoratedTangle b}

abbrev fourSlots (a : Movie K w v) (b : Movie K z w)
    (c : Movie K y z) (d : Movie K x y) :=
  splice (splice a b) (splice c d)

variable (a : Movie K w v) (b : Movie K z w)
    (c : Movie K y z) (d : Movie K x y)

lemma read_core : pullTimeField M core (fourSlots a b c d).val.field = (splice b c).val.field := by
  have t := splice_spec (splice a b) (splice c d)
  funext ⟨q, u⟩
  rcases tri_mid u with ⟨u,rfl⟩|rfl|⟨u,rfl⟩
  · rw [← skew_cancel (lowerReg.regular u)]
    change gaugePull (Ambient M) (lowerMap M) 1 (pullTimeField M core _) (q, u) =
      gaugePull (Ambient M) (lowerMap M) 1 _ (q, u)
    rw [through core_L pos_lowerMap pos_upperMap pos_lowerMap,
      t.lower, (splice_spec c d).upper, (splice_spec b c).lower]
  · rw [(splice_spec b c).seam]
    refine (gaugePull_mono ?_).trans (gaugePull_comp_one
      (LocalDiffeoAt.smoothAt (pos_timeMap (core_pos _)).regular) smoothAt_fst z.field)
    change (fourSlots a b c d).val.field (q, core midTime) = still z (q, core midTime)
    rw [core_mid, t.seam]
  · rw [← skew_cancel (upperReg.regular u)]
    change gaugePull (Ambient M) (upperMap M) 1 (pullTimeField M core _) (q, u) =
      gaugePull (Ambient M) (upperMap M) 1 _ (q, u)
    rw [through core_H pos_upperMap pos_lowerMap pos_upperMap,
      t.upper, (splice_spec a b).lower, (splice_spec b c).upper]

abbrev top (a : Movie K w v) :=
  a.val.labeledGerms.map (LabeledGerm.map (CylinderMovie.cylinder M) (upperMap M ∘ upperMap M))

abbrev bot (d : Movie K x y) :=
  d.val.labeledGerms.map (LabeledGerm.map (CylinderMovie.cylinder M) (lowerMap M ∘ lowerMap M))

lemma placed :
    Placed (corePlace M).f 1 (top a) (bot d)
      (splice b c).val (fourSlots a b c d).val where
  field := read_core ..
  labeledGerms := by
    change _ = _ ++ (splice b c).val.labeledGerms.map (LabeledGerm.map _ (timeMap M core)) ++ _
    rw [(splice_spec (splice a b) (splice c d)).pins,
      (splice_spec a b).pins, (splice_spec c d).pins, (splice_spec b c).pins]
    simp only [List.map_append, List.map_map, ← LabeledGerm.map_comp, List.append_assoc]
    rw [core_L, core_H]

omit [HasMovieOperations] in
lemma disjoint_core_tips :
    Disjoint (range (corePlace M).f) (centers (top a ++ bot d)) := by
  rw [centers_append, top, bot, centers_map, centers_map]
  refine disjoint_left.mpr ?_
  rintro _ ⟨q,rfl⟩ (⟨p,_,e⟩|⟨p,_,e⟩)
  · have e : (1+(1+p.2.val)/2)/2 = (1/2+q.2.val)/2 :=
      congrArg Subtype.val (congrArg Prod.snd e)
    linarith [p.2.property.1, q.2.property.2]
  · have e : p.2.val/2/2 = (1/2+q.2.val)/2 :=
      congrArg Subtype.val (congrArg Prod.snd e)
    linarith [p.2.property.2, q.2.property.1]

variable (b' : Movie K z' w) (c' : Movie K y z')

lemma off : EqOn (fourSlots a b c d).val.field (fourSlots a b' c' d).val.field
    (range (corePlace M).f)ᶜ := by
  have s := (splice_spec (splice a b) (splice c d))
  have t := (splice_spec (splice a b') (splice c' d))
  rintro ⟨q, u⟩ hu
  rcases tri_mid u with ⟨u,rfl⟩|rfl|⟨u,rfl⟩
  · rw [← skew_cancel (lowerReg.regular u)]
    change gaugePull (Ambient M) (lowerMap M) 1 _ (q, u) =
      gaugePull (Ambient M) (lowerMap M) 1 _ (q, u)
    rw [s.lower, t.lower]
    refine (splice_spec c d).box.offL (splice_spec c' d).box ?_
    rintro ⟨⟨_, t⟩, e⟩
    obtain rfl : upper t = u := congrArg Prod.snd e
    exact hu ⟨(q, lower t), Prod.ext rfl (core_low t)⟩
  · exact (hu ⟨(q, midTime), Prod.ext rfl core_mid⟩).elim
  · rw [← skew_cancel (upperReg.regular u)]
    change gaugePull (Ambient M) (upperMap M) 1 _ (q, u) =
      gaugePull (Ambient M) (upperMap M) 1 _ (q, u)
    rw [s.upper, t.upper]
    refine (splice_spec a b).box.offR (splice_spec a b').box ?_
    rintro ⟨⟨_, t⟩, e⟩
    obtain rfl : lower t = u := congrArg Prod.snd e
    exact hu ⟨(q, upper t), Prod.ext rfl (core_high t)⟩

lemma slide (m : Isotopic (splice b c) (splice b' c')) :
    Isotopic (fourSlots a b c d) (fourSlots a b' c' d) :=
  Motion.vary m (fourSlots a b c d).admissible GaugeOn.refl
    (placed ..) (disjoint_core_tips a d) (placed ..) (off ..)

end FourSlots

/-- Associativity up to motion. -/
theorem splice_assoc (a : Movie K z w) (b : Movie K y z) (c : Movie K x y) :
    Isotopic (splice (splice a b) c) (splice a (splice b c)) :=
  ((Isotopic.refl _).splice (idle_splice c).symm).trans
    ((FourSlots.slide a b (idle K y) c (idle K z) b
      ((splice_idle b).trans (idle_splice b).symm)).trans
      ((splice_idle a).splice (Isotopic.refl _)))

end

end OAI.Geometry.Skein.CylinderMovie
