import OAI.Geometry.Skein.BallGerm.Pullback
import OAI.Geometry.Skein.CylinderMovie.RegularSlices
import OAI.Geometry.Skein.RegularProfiles

/-!
Cutting at regular times and varying the relative speeds gives a homotopy between a movie segment
and the concatenation of its parts.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open scoped ContDiff

variable {h : PhaseMode} {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2}
  {b : Background h M} {x y : DecoratedTangle b}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

abbrev timeMap (M : Manifold.Collars.CollaredPiece 2) (f : OpenUnit → OpenUnit) :
    (CylinderMovie.cylinder M).X → (CylinderMovie.cylinder M).X := Prod.map id f

abbrev pullTime (f : OpenUnit → OpenUnit) (a : Picture K M) : Picture K M :=
  restriction (CylinderMovie.cylinder M) (timeMap M f) 1 a

variable {f : OpenUnit → OpenUnit}

/-- Time function compatible with a picture. -/
structure AdmissibleReparametrization (f : OpenUnit → OpenUnit) (a : Picture K M) : Prop where
  smooth (t) : SmoothAt openUnitInterval openUnitInterval f t
  mono : Monotone f
  positive_or_regular (t) : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation Manifold.Orientation.openIntervalOrientation f t ∨ CylinderMovie.Regular a (f t)

lemma meek_timeMap (M : Manifold.Collars.CollaredPiece 2) (hf : Monotone f) :
    InjectiveAtRegularPoints (CylinderMovie.cylinder M) (CylinderMovie.cylinder M)
      (timeMap M f) := by
  rintro ⟨q, t⟩ ⟨q', u⟩ hr he
  have h' : f t = f u := congrArg Prod.snd he
  refine Prod.ext (show q = q' from congrArg Prod.fst he) ?_
  change OpenUnit at t u
  rcases lt_trichotomy t u with ht|ht|ht
  · have hn : ∀ᶠ v in 𝓝 (f t), v ≤ f t :=
      (continuous_const.prodMk continuous_id).continuousAt (x := f t)
        |>.eventually (hr.lift (p := fun z => z.2 ≤ f t)
          ((continuous_snd.continuousAt.eventually (gt_mem_nhds ht)).mono
            (fun z hz => (hf hz.le).trans_eq h'.symm)))
    obtain ⟨v, hv⟩ := (frequently_gt_nhds (f t)).and_eventually hn |>.exists
    exact (hv.1.not_ge hv.2).elim
  · exact ht
  · have hn : ∀ᶠ v in 𝓝 (f t), f t ≤ v :=
      (continuous_const.prodMk continuous_id).continuousAt (x := f t)
        |>.eventually (hr.lift (p := fun z => f t ≤ z.2)
          ((continuous_snd.continuousAt.eventually (lt_mem_nhds ht)).mono
            (fun z hz => h'.trans_le (hf hz.le))))
    obtain ⟨v, hv⟩ := (frequently_lt_nhds (f t)).and_eventually hn |>.exists
    exact (hv.1.not_ge hv.2).elim

lemma smooth_timeMap {z : (CylinderMovie.cylinder M).X}
    (hf : SmoothAt openUnitInterval openUnitInterval f z.2) :
    SmoothAt (Ambient M) (Ambient M) (timeMap M f) z :=
  smoothAt_fst.pair (hf.comp smoothAt_snd)

lemma slice_pullTime {a : Picture K M} {t} (hf : SmoothAt openUnitInterval openUnitInterval f t) :
    slice t (pullTime f a).field = slice (f t) a.field :=
  funext fun q => gaugePull_comp_one (x := q) (f := sliceInclusion t) smooth_sliceInclusion
    (smooth_timeMap hf) _

lemma pos_timeMap {z : (CylinderMovie.cylinder M).X}
    (hf : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation f z.2) :
    Manifold.Orientation.PreservesOrientationAt (CylinderMovie.cylinder M).orientation
      (CylinderMovie.cylinder M).orientation (timeMap M f) z := by
  change Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.withOpenInterval _)
    (Manifold.Orientation.withOpenInterval _) _ _
  rw [Manifold.Orientation.withOpenInterval_eq]
  exact ((Manifold.Orientation.PreservesOrientation.identity _).pointwise z.1).prod hf

theorem AdmissibleReparametrization.supported {a : Movie K x y}
    (hf : AdmissibleReparametrization f a.val) :
    AdmissiblePullback (U := CylinderMovie.cylinder M) (timeMap M f) a.val where
  smooth _ := smooth_timeMap (hf.smooth _)
  injectiveAtRegularPoints := meek_timeMap M hf.mono
  center := by
    rintro ⟨q, t⟩ h
    rcases hf.positive_or_regular t with hp|hg
    · exact pos_timeMap hp
    exact ((hg q).avoid h).elim
  cross := by
    rintro ⟨q, t⟩ he hz
    rcases hf.positive_or_regular t with hp|hg
    · exact ((a.admissible.phaseCompatible _ he).regularFrame.surjective hz).comp
        (LocalDiffeoAt.bij (pos_timeMap (M := M) (z := (q, t)) hp).regular).2
    · have h := (hg q).lit hz
      rw [← slice_pullTime (hf.smooth t)] at h
      intro w
      obtain ⟨v, hv⟩ := h w
      exact ⟨(v, 0), (slice_w ..).symm.trans hv⟩

theorem AdmissibleReparametrization.spec {a : Movie K x y}
    (hf : AdmissibleReparametrization f a.val) :
    Restriction (timeMap M f) 1 a.val (pullTime f a.val) :=
  hf.supported.isRestriction a.admissible _

theorem AdmissibleReparametrization.admissible {a : Movie K x y}
    (hf : AdmissibleReparametrization f a.val) :
    Admissible h (ambientWeight b) (pullTime f a.val) :=
  hf.spec.admissible hf.supported a.admissible .refl

theorem pullTime_still {a : Picture K M} {q : M.inside.X} {t}
    (hf : SmoothAt openUnitInterval openUnitInterval f t)
    (h : a.field (q, f t) = still x (q, f t)) :
    (pullTime f a).field (q, t) = still x (q, t) :=
  (gaugePull_mono (f := timeMap M f) h).trans
    (gaugePull_comp_one (smooth_timeMap hf) smoothAt_fst x.field)

theorem pullTime_flat {a : Picture K M} {u}
    (hu : slice u a.field = x.field) {t}
    (he : ∀ᶠ v in 𝓝 t, f v = u)
    (q : M.inside.X) :
    (pullTime f a).field (q, t) = still x (q, t) := by
  rw [still, ← hu, slice, gaugePull_comp_one smoothAt_fst smooth_sliceInclusion]
  exact gaugePull_germ a.field
    (((continuous_snd.continuousAt (x := (q, t))).eventually he).mono
      (fun _ hz => Prod.ext rfl hz)) rfl

section
variable {b : P.X → Background h M} {x y x' y' : ∀ p, DecoratedTangle (b p)}
    {a : ∀ p, Movie K (x p) (y p)}
    {a' : ∀ p, Movie K (x' p) (y' p)}

/-- Rolling criterion independent of spatial off-compact test. -/

theorem PictureFamily.reparametrizeTime {f : P.X → OpenUnit → OpenUnit}
    (ha : PictureFamily P s a)
    (ht : ∀ p ∈ s, AdmissibleReparametrization (f p) (a p).val)
    (hf : ∀ z : P.X × OpenUnit, z.1 ∈ s →
      SmoothGermWithin (P.prod openUnitInterval) openUnitInterval (uncurry f) (Prod.fst ⁻¹' s) z)
    (hr : FixedCenters P s (fun p => (a p).val) (fun p => range (timeMap M (f p))))
    (he : ∀ p ∈ s, (a' p).val = pullTime (f p) (a p).val)
    (hx : DecoratedTangleFamilyOn P s x') (hy : DecoratedTangleFamilyOn P s y')
    (hl : ∀ᶠ t in startFilter, ∀ p ∈ s, ∀ q, (a' p).val.field (q, t) = still (x' p) (q, t))
    (hh : ∀ᶠ t in endFilter, ∀ p ∈ s, ∀ q, (a' p).val.field (q, t) = still (y' p) (q, t)) :
    PictureFamily P s a' := by
  let d (z : P.X × (CylinderMovie.cylinder M).X) := (z.1, z.2.2)
  have hd z :
      SmoothGermWithin (P.prod (Ambient M)) (P.prod openUnitInterval) d (Prod.fst ⁻¹' s) z :=
    (smoothAt_fst.pair smoothAt_snd.snd).smoothGermWithin
  have hg :
      PullbackFamily (U := CylinderMovie.cylinder M) P s (fun p => timeMap M (f p))
        (fun p => (a p).val) :=
    ⟨fun p hp => (ht p hp).supported,
      fun z hz => smoothAt_snd.fst.smoothGermWithin.pair
        ((hf (d z) hz).comp (A := P.prod (Ambient M)) (B := P.prod openUnitInterval) (f := d) (x := z) (hd z) hz self_mem_nhdsWithin), hr⟩

  refine ⟨hx, hy, hg.diagramFamily (g := fun _ => 1) ha.regularFamily .refl ?_, hl, hh, ?_⟩
  · intro p hp
    rw [he p hp]
    exact (ht p hp).spec
  · filter_upwards [ha.off, ha.start.agree hx] with q h k p hp t
    rw [he p hp]
    exact (pullTime_still ((ht p hp).smooth t) (h p hp _)).trans (gaugePull_mono (k p hp))

end

open scoped Classical in
def toInterior (x : ℝ) : OpenUnit := if h : x ∈ OpenUnit then ⟨x, h⟩ else midTime

lemma toInterior_val {x : ℝ} (hx : x ∈ OpenUnit) : (toInterior x).val = x := by
  rw [toInterior, dite_eq_left hx]

lemma toInterior_positive {x : ℝ} (hx : x ∈ OpenUnit) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.openIntervalOrientation toInterior x :=
  (Manifold.Orientation.positive_pos_val.pointwise ⟨x, hx⟩).of_comp_right (by
    have e : toInterior ∘ ((↑) : OpenUnit → ℝ) = id :=
      funext fun t => Subtype.ext (toInterior_val t.property)
    rw [e]
    exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _)

lemma toInterior_smooth {x : ℝ} (hx : x ∈ OpenUnit) : SmoothAt R openUnitInterval toInterior x :=
  LocalDiffeoAt.smoothAt (toInterior_positive hx).regular

def twoSpeedFunction (l m u : OpenUnit) (p t : ℝ) :=
  l.val + transition ((1+p)*t) * (m.val-l.val) +
          transition ((1+p)*t-p) * (u.val-m.val)

def twoSpeedTime (l m u : OpenUnit) (p t : ℝ) : OpenUnit :=
  toInterior (twoSpeedFunction l m u p t)

variable {l m u : OpenUnit}

lemma transition_nonneg (x) : 0 ≤ transition x := Real.smoothTransition.nonneg _

lemma transition_le (x) : transition x ≤ 1 := Real.smoothTransition.le_one _

lemma transition_mono : Monotone transition :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

lemma transition_cd : ContDiff ℝ ∞ transition := by
  unfold transition; exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma transition_speed (x) : 0 < deriv transition x ∨ transition x = 0 ∨ transition x = 1 := by
  rcases le_or_gt (3*x-1) 0 with h|h
  · exact Or.inr (Or.inl (Real.smoothTransition.zero_of_nonpos h))
  rcases le_or_gt 1 (3*x-1) with k|k
  · exact Or.inr (Or.inr (Real.smoothTransition.one_of_one_le k))
  left
  have d := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have e := (d (3*x-1)).hasDerivAt.comp x
    (((hasDerivAt_id' x).const_mul 3).sub_const 1)
  change HasDerivAt transition _ x at e
  rw [e.deriv]
  exact mul_pos (PrismEvaluation.step_d ⟨h, k⟩) (by norm_num)

section
variable (hl : l ≤ m) (hu : m ≤ u)
include hl hu

lemma twoSpeedFunction_mem (p t) : twoSpeedFunction l m u p t ∈ Icc l.val u.val :=
  ⟨(le_add_of_nonneg_right (mul_nonneg (transition_nonneg _) (sub_nonneg.mpr hl))).trans
      (le_add_of_nonneg_right (mul_nonneg (transition_nonneg _) (sub_nonneg.mpr hu))),
    by
      have a := mul_le_of_le_one_left (sub_nonneg.mpr (show l.val ≤ m.val from hl))
        (transition_le ((1+p)*t))
      have b := mul_le_of_le_one_left (sub_nonneg.mpr (show m.val ≤ u.val from hu))
        (transition_le ((1+p)*t-p))
      unfold twoSpeedFunction; linarith⟩

lemma twoSpeedFunction_pos (p t) : twoSpeedFunction l m u p t ∈ OpenUnit :=
  ⟨l.property.1.trans_le (twoSpeedFunction_mem hl hu p t).1,
    (twoSpeedFunction_mem hl hu p t).2.trans_lt u.property.2⟩

lemma twoSpeedTime_val (p t) : (twoSpeedTime l m u p t).val = twoSpeedFunction l m u p t :=
  toInterior_val (twoSpeedFunction_pos hl hu _ _)

lemma twoSpeedTime_mem (p t) : twoSpeedTime l m u p t ∈ Icc l u := by
  change (twoSpeedTime l m u p t).val ∈ Icc l.val u.val
  rw [twoSpeedTime_val hl hu]
  exact twoSpeedFunction_mem hl hu p t

lemma twoSpeedTime_mono {p} (hp : 0 ≤ p) : Monotone (twoSpeedTime l m u p) := by
  intro x y e
  change (twoSpeedTime _ _ _ _ _).val ≤ (twoSpeedTime _ _ _ _ _).val
  rw [twoSpeedTime_val hl hu, twoSpeedTime_val hl hu]
  have h := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+p)
  exact add_le_add
    (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (transition_mono h) (sub_nonneg.mpr hl)))
    (mul_le_mul_of_nonneg_right (transition_mono (sub_le_sub h le_rfl)) (sub_nonneg.mpr hu))

lemma twoSpeedFunction_speed {p} (hp : 0 ≤ p) (t) :
    0 < deriv (twoSpeedFunction l m u p) t ∨
      twoSpeedFunction l m u p t ∈ ({l.val, m.val, u.val} : Set ℝ) := by
  let A := (1+p)*t
  let B := A-p
  have d := transition_cd.differentiable (by simp)
  have de := (hasDerivAt_id' t).const_mul (1+p)
  have e := ((((d A).hasDerivAt.comp t de).mul_const (m.val-l.val)).const_add l.val).add
    (((d B).hasDerivAt.comp t (de.sub_const p)).mul_const (u.val-m.val))
  change HasDerivAt (twoSpeedFunction l m u p) _ t at e
  rw [e.deriv]

  rw [mul_one]
  have hq : 0 < 1+p := by positivity
  have nn (v : ℝ) := mul_nonneg (transition_mono.deriv_nonneg (x := v)) hq.le
  have ha := mul_nonneg (nn A) (sub_nonneg.mpr (show l.val ≤ m.val from hl))
  have hb := mul_nonneg (nn B) (sub_nonneg.mpr (show m.val ≤ u.val from hu))
  rcases lt_or_eq_of_le ha with h|h
  · exact Or.inl (add_pos_of_pos_of_nonneg h hb)
  rcases lt_or_eq_of_le hb with k|k
  · exact Or.inl (add_pos_of_nonneg_of_pos ha k)
  right
  change l.val + transition A * _ + transition B * _ ∈ _
  by_cases hz : transition A = 0
  · have hz' := le_antisymm
      ((transition_mono (show B ≤ A from sub_le_self _ hp)).trans_eq hz) (transition_nonneg _)
    simp [hz, hz']
  rw [show l.val + transition A * (m.val-l.val) = m.val from ?_]
  · rcases mul_eq_zero.mp k.symm with h|h
    · rcases transition_speed B with e|e|e
      · exact ((mul_pos e hq).ne' h).elim
      · simp [e]
      · rw [e, one_mul, add_sub_cancel]; simp
    · simp [h]
  · rcases mul_eq_zero.mp h.symm with h|h
    · rcases transition_speed A with e|e|e
      · exact ((mul_pos e hq).ne' h).elim
      · exact (hz e).elim
      · rw [e, one_mul, add_sub_cancel]
    · simp [sub_eq_zero.mp h]

end

lemma twoSpeedTime_smoothOn {l m u : P.X → OpenUnit} {p t : P.X → ℝ}
    {z : P.X} (hz : z ∈ s)
    (hl : SmoothGermWithin P openUnitInterval l s z) (hm : SmoothGermWithin P openUnitInterval m s
        z) (hu : SmoothGermWithin P openUnitInterval u s z)
    (hlm : l z ≤ m z) (hmu : m z ≤ u z)
    (hp : SmoothGermWithin P R p s z) (ht : SmoothGermWithin P R t s z) :
    SmoothGermWithin P openUnitInterval (fun q => twoSpeedTime (l q) (m q) (u q) (p q) (t q)) s
      z := by
  have h1 : SmoothGermWithin P R (fun _ => (1 : ℝ)) s z := (smoothAt_const _).smoothGermWithin
  have hw := (h1.add hp).mul ht
  have hl := (pos_localDiffeo _).smoothAt.compOn hl hz
  have hm := (pos_localDiffeo _).smoothAt.compOn hm hz
  have hu := (pos_localDiffeo _).smoothAt.compOn hu hz
  exact (toInterior_smooth (twoSpeedFunction_pos hlm hmu _ _)).compOn
    ((hl.add ((hw.post _ transition_cd (Module.finrank_self ℝ)).mul (hm.sub hl))).add
      (((hw.sub hp).post _ transition_cd (Module.finrank_self ℝ)).mul (hu.sub hm))) hz

lemma twoSpeedFunction_cd (l m u) (p) : ContDiff ℝ ∞ (twoSpeedFunction l m u p) :=
  (contDiff_const.add ((transition_cd.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const)).add
    ((transition_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)

lemma twoSpeedTime_smooth (hl : l ≤ m) (hu : m ≤ u) (p t) :
    SmoothAt R openUnitInterval (twoSpeedTime l m u p) t :=
  (toInterior_smooth (twoSpeedFunction_pos hl hu _ _)).comp (B := R)
    (smoothAt_of_global (twoSpeedFunction_cd _ _ _ _).contMDiff _)

abbrev twoSpeedReparam (l m u : OpenUnit) (p : ℝ) (t : OpenUnit) := twoSpeedTime l m u p t.val

structure ThreeCuts (a : Picture K M) (l m u : OpenUnit) (p : ℝ) : Prop where
  lm : l ≤ m
  mu : m ≤ u
  span : p ∈ unitIntervalSet
  low : CylinderMovie.Regular a l
  mid : CylinderMovie.Regular a m
  high : CylinderMovie.Regular a u

lemma ThreeCuts.admissibleReparametrization {a : Picture K M} {p} (h : ThreeCuts a l m u p) :
    AdmissibleReparametrization (twoSpeedReparam l m u p) a where
  smooth t := (twoSpeedTime_smooth h.lm h.mu p _).comp (pos_localDiffeo t).smoothAt
  mono := fun _ _ e => twoSpeedTime_mono h.lm h.mu h.span.1 e
  positive_or_regular t := by
    rcases twoSpeedFunction_speed h.lm h.mu h.span.1 t with d|e
    · left
      exact (Manifold.Orientation.positive_pos_val.pointwise t).comp
        ((Manifold.Orientation.positiveAt_real (.of_forall fun _ => (twoSpeedFunction_cd ..).contDiffAt) d).comp
          (toInterior_positive (twoSpeedFunction_pos h.lm h.mu _ _)))
    · right
      rw [← twoSpeedTime_val h.lm h.mu] at e
      unfold twoSpeedReparam
      rcases e with e|e|e
      · rw [Subtype.ext e]; exact h.low
      · rw [Subtype.ext e]; exact h.mid
      · rw [Subtype.ext (show _ = _ from e)]; exact h.high

lemma twoSpeedTime_start (l m u) {p t : ℝ} (hp : p ∈ unitIntervalSet) (ht : t ≤ 1/6) :
    twoSpeedTime l m u p t = l := by
  have e : transition ((1+p)*t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      have := mul_le_mul_of_nonneg_left ht
        (show 0 ≤ 1+p by linarith [hp.1])
      linarith [hp.2])
  have e' : transition ((1+p)*t-p) = 0 :=
    le_antisymm ((transition_mono (sub_le_self _ hp.1)).trans_eq e) (transition_nonneg _)
  rw [twoSpeedTime, twoSpeedFunction, e, e', zero_mul, zero_mul, add_zero, add_zero]
  exact Subtype.ext (toInterior_val l.property)

lemma twoSpeedTime_finish (l m u) {p t : ℝ} (hp : p ∈ unitIntervalSet) (ht : 5/6 ≤ t) :
    twoSpeedTime l m u p t = u := by
  have e : transition ((1+p)*t-p) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      have := mul_le_mul_of_nonneg_left ht
        (show 0 ≤ 1+p by linarith [hp.1])
      linarith [hp.2])
  have e' : transition ((1+p)*t) = 1 :=
    le_antisymm (transition_le _) (e.ge.trans (transition_mono (sub_le_self _ hp.1)))
  rw [twoSpeedTime, twoSpeedFunction, e, e', one_mul, one_mul, add_sub_cancel, add_sub_cancel]
  exact Subtype.ext (toInterior_val u.property)

lemma range_timeMap (f : OpenUnit → OpenUnit) :
    range (timeMap M f) = Prod.snd ⁻¹' range f := by
  ext ⟨q, t⟩
  exact ⟨by rintro ⟨⟨q,t⟩,e⟩; rw [← e]; exact ⟨t,rfl⟩,
    by rintro ⟨s,hs⟩; exact ⟨(q,s),Prod.ext rfl hs⟩⟩

lemma range_twoSpeedReparam (hl : l ≤ m) (hu : m ≤ u) {p} (hp : p ∈ unitIntervalSet) :
    range (twoSpeedReparam l m u p) = Icc l u := by
  have hc : Continuous (twoSpeedTime l m u p) :=
    continuous_iff_continuousAt.mpr fun _ => (twoSpeedTime_smooth hl hu p _).continuous
  refine Subset.antisymm (range_subset_iff.mpr fun _ => twoSpeedTime_mem hl hu p _) ?_
  have h := intermediate_value_Icc (show (1/6 : ℝ) ≤ 5/6 by norm_num) hc.continuousOn
  rw [twoSpeedTime_start _ _ _ hp le_rfl, twoSpeedTime_finish _ _ _ hp le_rfl] at h
  intro y hy
  obtain ⟨t, ht, rfl⟩ := h hy
  exact ⟨⟨t, (by linarith [ht.1]), (by linarith [ht.2])⟩, rfl⟩

abbrev slab (M : Manifold.Collars.CollaredPiece 2) (l u : OpenUnit) :
    Set (CylinderMovie.cylinder M).X :=
  Prod.snd ⁻¹' Icc l u

lemma ThreeCuts.range {a : Picture K M} {p} (h : ThreeCuts a l m u p) :
    Set.range (timeMap M (twoSpeedReparam l m u p)) = slab M l u := by
  rw [range_timeMap, range_twoSpeedReparam h.lm h.mu h.span]

lemma startFilter_bound : ∀ᶠ t : OpenUnit in startFilter, (t : ℝ) < 1/6 :=
  tendsto_comap.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/6))

lemma endFilter_bound : ∀ᶠ t : OpenUnit in endFilter, 5/6 < (t : ℝ) :=
  tendsto_comap.eventually (lt_mem_nhds (by norm_num : 5/6 < (1 : ℝ)))

lemma twoSpeedTime_initialSlice (a : Movie K x y) {p} (hp : p ∈ unitIntervalSet)
    (hl : CylinderMovie.Regular a.val l)
    {t : OpenUnit} (ht : t.val < 1/6) (q) :
    (pullTime (twoSpeedReparam l m u p) a.val).field (q, t) = still (regularSlice a hl) (q, t) :=
  pullTime_flat (regularSlice_field a hl).symm
    ((continuous_subtype_val.continuousAt.eventually (gt_mem_nhds ht)).mono
      (fun _ ht => twoSpeedTime_start _ _ _ hp ht.le)) q

lemma twoSpeedTime_finalSlice (a : Movie K x y) {p} (hp : p ∈ unitIntervalSet)
    (hu : CylinderMovie.Regular a.val u)
    {t : OpenUnit} (ht : 5/6 < t.val) (q) :
    (pullTime (twoSpeedReparam l m u p) a.val).field (q, t) = still (regularSlice a hu) (q, t) :=
  pullTime_flat (regularSlice_field a hu).symm
    ((continuous_subtype_val.continuousAt.eventually (lt_mem_nhds ht)).mono
      (fun _ ht => twoSpeedTime_finish _ _ _ hp ht.le)) q

def binaryClip (a : Movie K x y) {p} (h : ThreeCuts a.val l m u p) :
    Movie K (regularSlice a h.low) (regularSlice a h.high) :=
  ⟨pullTime (twoSpeedReparam l m u p) a.val, h.admissibleReparametrization.admissible,
    startFilter_bound.mono (fun _ ht => twoSpeedTime_initialSlice a h.span h.low ht),
    endFilter_bound.mono (fun _ ht => twoSpeedTime_finalSlice a h.span h.high ht),
    (a.endCondition.off.and (x.agree (regularSlice a h.low))).mono
      (fun _ hq t => (pullTime_still (h.admissibleReparametrization.smooth t) (hq.1 _)).trans (gaugePull_mono hq.2))⟩

theorem flat_threeCuts {a : Picture K M} (hl : CylinderMovie.Regular a l)
    (hu : CylinderMovie.Regular a u) (le : l ≤ u) :
    ThreeCuts a l l u 0 := ⟨le_rfl, le, ⟨le_rfl, zero_le_one⟩, hl, hl, hu⟩

def clip (a : Movie K x y) (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u)
    (le : l ≤ u) :
    Movie K (regularSlice a hl) (regularSlice a hu) :=
  binaryClip a (flat_threeCuts hl hu le)

abbrev clipReparam (l u : OpenUnit) (t : OpenUnit) := twoSpeedReparam l l u 0 t

lemma clip_spec (a : Movie K x y) (hl : CylinderMovie.Regular a.val l)
    (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    Restriction (timeMap M (clipReparam l u)) 1 a.val (clip a hl hu le).val :=
  (flat_threeCuts hl hu le).admissibleReparametrization.spec

lemma clipReparam_val (hl : l ≤ u) (t : OpenUnit) :
    (clipReparam l u t).val = l.val + transition t.val * (u.val - l.val) := by
  rw [clipReparam, twoSpeedReparam, twoSpeedTime_val le_rfl hl]
  simp [twoSpeedFunction]

lemma binaryClip_zero (a : Movie K x y) (h : ThreeCuts a.val l m u 0) :
    binaryClip a h = clip a h.low h.high (h.lm.trans h.mu) := by
  refine Subtype.ext (congrArg (fun f => pullTime f a.val) (funext fun t => ?_))
  change twoSpeedReparam _ _ _ _ _ = clipReparam _ _ _
  apply Subtype.ext
  rw [twoSpeedReparam, twoSpeedTime_val h.lm h.mu, clipReparam_val (h.lm.trans h.mu),
      twoSpeedFunction]
  simp only [add_zero, one_mul, sub_zero]
  ring

theorem Regular.no_tip {a : Picture K M} {t} (ht : CylinderMovie.Regular a t)
    {z} (hz : z ∈ a.centers) : z.2 ≠ t :=
  fun e => (ht z.1).avoid (e ▸ hz)

abbrev below (M : Manifold.Collars.CollaredPiece 2) (t : OpenUnit) :
    Set (CylinderMovie.cylinder M).X :=
  Prod.snd ⁻¹' Iio t

lemma stillDots_below {a : P.X → Picture K M}
    (hs : IsPreconnected s) {t : P.X → OpenUnit} (hc : ContinuousOn t s)
    (ht : ∀ z ∈ s, CylinderMovie.Regular (a z) (t z)) :
    FixedCenters P s a (fun z => below M (t z)) := by
  intro f cf df z hz w hw h
  change (f w).2 < t w
  by_contra he
  obtain ⟨p, hp, e⟩ := hs.intermediate_value₂ hz hw cf.snd hc
    (show (f z).2 ≤ t z from le_of_lt h) (not_lt.mp he)
  exact (ht p hp).no_tip (df p hp) e

lemma mem_slab {a : Picture K M} (hu : CylinderMovie.Regular a u) {z} (hz : z ∈ a.centers) :
    z ∈ slab M l u ↔ z ∈ below M u ∧ z ∉ below M l := by
  change (l ≤ z.2 ∧ z.2 ≤ u) ↔ z.2 < u ∧ ¬z.2 < l
  rw [and_comm, not_lt, lt_iff_le_and_ne, and_iff_left (hu.no_tip hz)]

variable {b : P.X → Background h M} {x y x' y' : ∀ z, DecoratedTangle (b z)}
    {a : ∀ z, Movie K (x z) (y z)}
    {a' : ∀ z, Movie K (x' z) (y' z)}
    {l m u : P.X → OpenUnit}

abbrev Timed (P : OpenManifold k) (s : Set P.X) (t : P.X → OpenUnit) :=
  ∀ z ∈ s, SmoothGermWithin P openUnitInterval t s z

theorem PictureFamily.binary (ha : PictureFamily P s a) (hs : IsPreconnected s)
    (cl : Timed P s l) (cm : Timed P s m) (cu : Timed P s u)
    {p : P.X → ℝ} (cp : ∀ z ∈ s, SmoothGermWithin P R p s z)
    (h : ∀ z ∈ s, ThreeCuts (a z).val (l z) (m z) (u z) (p z))
    (hx : ∀ z hz, regularSlice (a z) (h z hz).low = x' z)
    (hy : ∀ z hz, regularSlice (a z) (h z hz).high = y' z)
    (he : ∀ z hz, (a' z).val = (binaryClip (a z) (h z hz)).val) :
    PictureFamily P s a' := by
  refine ha.reparametrizeTime (fun z hz => (h z hz).admissibleReparametrization) ?_ ?_ he
    (ha.regularSlice_wide cl _ hx) (ha.regularSlice_wide cu _ hy) ?_ ?_
  · intro z hz
    have hv : SmoothGermWithin (P.prod openUnitInterval) P Prod.fst (Prod.fst ⁻¹' s) z :=
      smoothAt_fst.smoothGermWithin
    exact twoSpeedTime_smoothOn (P := P.prod openUnitInterval) hz
      ((cl _ hz).comp hv hz self_mem_nhdsWithin)
      ((cm _ hz).comp hv hz self_mem_nhdsWithin)
      ((cu _ hz).comp hv hz self_mem_nhdsWithin)
      (h _ hz).lm (h _ hz).mu
      ((cp _ hz).comp hv hz self_mem_nhdsWithin)
      ((pos_localDiffeo _).smoothAt.comp smoothAt_snd).smoothGermWithin

  · intro f cf df z hz w hw
    dsimp only
    rw [(h z hz).range, (h w hw).range,
      mem_slab (h z hz).high (df z hz), mem_slab (h w hw).high (df w hw)]
    exact fun h' => ⟨
      stillDots_below hs (fun z hz => (cu z hz).continuous hz)
        (fun z hz => (h z hz).high) f cf df z hz w hw h'.1,
      mt (stillDots_below hs (fun z hz => (cl z hz).continuous hz)
        (fun z hz => (h z hz).low) f cf df w hw z hz) h'.2⟩
  · filter_upwards [startFilter_bound] with t ht z hz q
    rw [he z hz, ← hx z hz]
    exact twoSpeedTime_initialSlice _ (h _ hz).span _ ht q
  · filter_upwards [endFilter_bound] with t ht z hz q
    rw [he z hz, ← hy z hz]
    exact twoSpeedTime_finalSlice _ (h _ hz).span _ ht q

end

end OAI.Geometry.Skein.CylinderMovie
