module

public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Closure
public import OAI.NumberTheory.HeckeWeil.AR.Scores
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scores on event charts

Sufficient (not necessary) criterion: a bounded nonnegative function
whose superlevel events are representable defines a flag. Pairing,
trace and addition identities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Type*} [Flags X]
variable {C : EventChart (Obj X) μ} {z w : Ω → ℝ} {f g : X} {a : ℝ}

namespace EventChart
namespace Score

lemma congr (h : C.Score z f) (he : z =ᵐ[μ] w) : C.Score w f where
  lo_bot := h.lo_bot
  ae_nonneg := (he.and h.ae_nonneg).mono fun _ h => h.1 ▸ h.2
  bounded := by
    obtain ⟨b, hb⟩ := h.bounded
    exact ⟨b, (he.and hb).mono fun _ h => h.1 ▸ h.2⟩
  nonneg := h.nonneg
  has_cut ht := (h.has_cut ht).congr (he.mono fun _ he => by simp only [mem_ofPred, he])

lemma cut_nonpos (h : C.Score z f) (ha : a ≤ 0) : cut f a = ⊤ := by
  apply top_unique
  simpa only [cut_zero, ite_eq_left ha] using cut_mono h.nonneg a

lemma le (h : C.Score z f) (i : C.Score w g)
    (hz : ∀ᵐ r ∂μ, z r ≤ w r) : f ≤ g := by
  refine le_iff_cut.mpr fun t => ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [i.cut_nonpos ht]
    exact le_top
  exact (h.has_cut ht).le (i.has_cut ht) (hz.mono fun _ hz hx => hx.trans hz)

lemma eq (h : C.Score z f) (i : C.Score w g) (hz : z =ᵐ[μ] w) : f = g :=
  le_antisymm (h.le i hz.le) (i.le h hz.symm.le)

lemma unique (h : C.Score z f) (i : C.Score z g) : f = g :=
  h.eq i .rfl

lemma inCap (h : C.Score z f) (ha : 0 ≤ a) (hz : ∀ᵐ r ∂μ, z r ≤ a) : InCap 0 a f := by
  refine ⟨by rw [anchor_zero]; exact h.nonneg, le_anchor_iff.mpr fun t ht => ?_⟩
  rw [← h.lo_bot]
  exact (h.has_cut (ha.trans_lt ht)).eq C.empty (hz.mono fun _ hz =>
    iff_of_false (not_le.mpr (hz.trans_lt ht)) id)

lemma hasEvent (h : C.Score z f) (t : ℝ) : C.HasEvent {r | t ≤ z r} := by
  rcases le_or_gt t 0 with ht | ht
  · exact C.hasEvent_univ.congr (h.ae_nonneg.mono fun _ hz => iff_of_true trivial (ht.trans hz))
  exact (h.has_cut ht).hasEvent

lemma aemeasurable (h : C.Score z f) : AEMeasurable z μ :=
  NullMeasurable.aemeasurable (measurable_of_Ici fun t => (h.hasEvent t).nullMeasurable)

lemma norm_bounded (h : C.Score z f) : ∃ b, ∀ᵐ r ∂μ, ‖z r‖ ≤ b := by
  obtain ⟨b, hb⟩ := h.bounded
  refine ⟨b, ?_⟩
  filter_upwards [h.ae_nonneg, hb] with r hr hr'
  rwa [Real.norm_of_nonneg hr]

lemma integrable [IsFiniteMeasure μ] (h : C.Score z f) : Integrable z μ :=
  .of_bound h.aemeasurable.aestronglyMeasurable _ h.norm_bounded.choose_spec

lemma integrable_mul [IsFiniteMeasure μ] (h : C.Score z f) (i : C.Score w g) :
    Integrable (fun r => z r * w r) μ :=
  i.integrable.bdd_mul h.aemeasurable.aestronglyMeasurable h.norm_bounded.choose_spec

lemma zero (hlo : C.lo = ⊥) : C.Score (fun _ => 0) 0 where
  lo_bot := hlo
  ae_nonneg := Eventually.of_forall fun _ => le_rfl
  bounded := ⟨0, Eventually.of_forall fun _ => le_rfl⟩
  nonneg := le_rfl
  has_cut ht := by
    simp only [not_le.mpr ht, ofPred_false, cut_zero, ↓reduceIte, ← hlo]
    exact C.empty


lemma indicator (hlo : C.lo = ⊥) {A x} (hx : C.Has A x) :
    C.Score (A.indicator fun _ => 1) (ind x) where
  lo_bot := hlo
  ae_nonneg := Eventually.of_forall <| indicator_nonneg (fun _ _ => zero_le_one)
  bounded := ⟨1, Eventually.of_forall fun r => by by_cases hr : r ∈ A <;> simp [hr]⟩
  nonneg := ind_nonneg x
  has_cut {t} ht := by
    rw [cut_ind, ite_eq_right (not_le.mpr ht)]
    split
    · rename_i ht'
      exact hx.congr <| Eventually.of_forall fun r => by
        by_cases hr : r ∈ A <;> simp [hr, ht', ht]
    · rename_i ht'
      rw [← hlo]
      exact C.empty.congr <| Eventually.of_forall fun r => by
        by_cases hr : r ∈ A <;> simp [hr, ht', ht]

lemma dil (h : C.Score z f) (ha : 0 ≤ a) : C.Score (fun r => a * z r) (dil a f) := by
  rcases ha.eq_or_lt with he | ha'
  · simpa only [← he, zero_mul, dil_zero_left] using zero h.lo_bot
  refine ⟨h.lo_bot, h.ae_nonneg.mono fun _ => mul_nonneg ha, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.bounded
    exact ⟨a*b, hb.mono fun _ hr => mul_le_mul_of_nonneg_left hr ha⟩
  · simpa only [dil_zero] using dil_mono a h.nonneg
  · intro t ht
    rw [cut_dil ha']
    exact (h.has_cut (div_pos ht ha')).congr (Eventually.of_forall fun _ =>
      div_le_iff₀' ha')

variable [CutTheory X]

lemma inf (h : C.Score z f) (i : C.Score w g) :
    C.Score (fun r => min (z r) (w r)) (f ⊓ g) where
  lo_bot := h.lo_bot
  ae_nonneg := (h.ae_nonneg.and i.ae_nonneg).mono fun _ h => le_min h.1 h.2
  bounded := by
    obtain ⟨b, hb⟩ := h.bounded
    exact ⟨b, hb.mono fun _ hz => (min_le_left ..).trans hz⟩
  nonneg := le_inf h.nonneg i.nonneg
  has_cut ht := by
    simp_rw [cut_inf, le_min_iff, ofPred_and]
    exact (h.has_cut ht).inter (i.has_cut ht)

lemma sup (h : C.Score z f) (i : C.Score w g) :
    C.Score (fun r => max (z r) (w r)) (f ⊔ g) where
  lo_bot := h.lo_bot
  ae_nonneg := h.ae_nonneg.mono fun _ hz => hz.trans (le_max_left ..)
  bounded := by
    obtain ⟨b, hb⟩ := h.bounded
    obtain ⟨c, hc⟩ := i.bounded
    exact ⟨max b c, (hb.and hc).mono fun _ hr => max_le_max hr.1 hr.2⟩
  nonneg := h.nonneg.trans le_sup_left
  has_cut ht := by
    simp_rw [cut_sup, le_max_iff, ofPred_or]
    exact (h.has_cut ht).union (i.has_cut ht)

end Score

variable [IsFiniteMeasure μ]


lemma exists_score [CutTheory X] (hlo : C.lo = ⊥)
    (h0 : ∀ᵐ r ∂μ, 0 ≤ z r)
    (hz : ∃ b, ∀ᵐ r ∂μ, z r ≤ b)
    (he : ∀ t : ℝ, 0 < t → C.HasEvent {r | t ≤ z r}) :
    ∃ f, C.Score z f := by
  have he' (t : ℝ) : C.HasEvent {r | t ≤ z r} := by
    rcases le_or_gt t 0 with ht | ht
    · exact C.hasEvent_univ.congr (h0.mono fun _ hr => iff_of_true trivial (ht.trans hr))
    exact he t ht
  choose x hx using he'
  have left (t : ℝ) : ContinuousWithinAt x (Iic t) t := by
    refine tendsto_iff_seq_tendsto.mpr fun s hs => C.tendsto (fun n => hx (s n)) (hx t) ?_
    obtain ⟨ht, hle⟩ := tendsto_nhdsWithin_iff.mp hs
    refine Eventually.of_forall fun r => ?_
    rcases le_or_gt t (z r) with hr | hr
    · exact hle.mono fun _ h => iff_of_true (le_trans h hr) hr
    exact (ht.eventually (lt_mem_nhds hr)).mono fun _ h =>
      iff_of_false (not_le.mpr h) (not_le.mpr hr)
  let v (t : ℝ) := if t ≤ 0 then (⊤ : Obj X) else x t
  have fil : IsFil v := by
    obtain ⟨b, hb⟩ := hz
    refine isFil_bounded v ?_ ?_ 0 (max 0 b) (fun _ ht => ite_eq_left ht) ?_
    · intro t s hts
      by_cases ht : t ≤ 0
      · simp [v, ht]
      have hs : ¬ s ≤ 0 := fun h => ht (hts.trans h)
      simpa only [v, ite_eq_right ht, ite_eq_right hs] using
        (hx s).le (hx t) (Eventually.of_forall fun _ => le_trans hts)
    · intro t
      rcases le_or_gt t 0 with ht | ht
      · unfold ContinuousWithinAt
        rw [show v t = ⊤ by exact ite_eq_left ht]
        exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hs =>
          (ite_eq_left (le_trans hs ht)).symm)
      · unfold ContinuousWithinAt
        rw [show v t = x t by exact ite_eq_right (not_le.mpr ht)]
        exact (left t).tendsto.congr' (mem_nhdsWithin_of_mem_nhds <|
          (eventually_gt_nhds ht).mono fun _ hs => (ite_eq_right (not_le.mpr hs)).symm)
    · intro t ht
      obtain ⟨ht, hbt⟩ := max_lt_iff.mp ht
      rw [show v t = x t by exact ite_eq_right (not_le.mpr ht), ← hlo]
      exact (hx t).eq C.empty (hb.mono fun _ hr => iff_of_false (not_le.mpr (hr.trans_lt hbt)) id)
  obtain ⟨f, hf⟩ := exists_cut v fil
  refine ⟨f, hlo, h0, hz, le_iff_cut.mpr fun t => ?_, ?_⟩
  · rw [cut_zero, hf]
    dsimp only [v]
    split <;> simp
  · intro t ht
    rw [hf, show v t = x t by exact ite_eq_right (not_le.mpr ht)]
    exact hx t

end EventChart

namespace Prechart.HasEvent

variable {L : Type*} [RankLat L] {D : EventChart L μ}

/-- Weak superlevels follow from positive strict superlevels. -/
lemma le_of_lt (hz : ∀ t : ℝ, 0 < t → D.HasEvent {r | t < z r}) (a : ℝ) (ha : 0 < a) :
    D.HasEvent {r | a ≤ z r} := by
  have eq : {r | a ≤ z r} = ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ∈ Ioo 0 a), {r | (q : ℝ) < z r} := by
    ext r
    simp only [mem_iInter, mem_ofPred]
    constructor
    · exact fun h q hq => hq.2.trans_le h
    intro h
    by_contra! hr
    obtain ⟨q, hq, hqa⟩ := exists_rat_btwn (max_lt ha hr)
    obtain ⟨h0, hz⟩ := max_lt_iff.mp hq
    exact hz.asymm (h q ⟨h0, hqa⟩)
  rw [eq]
  exact .iInter fun _ => .iInter fun h => hz _ h.1

lemma lt_of_le (hz : ∀ t : ℝ, 0 < t → D.HasEvent {r | t ≤ z r}) (a : ℝ) (ha : 0 ≤ a) :
    D.HasEvent {r | a < z r} := by
  have eq : {r | a < z r} = ⋃ q : ℚ, ⋃ (_ : a < (q : ℝ)), {r | (q : ℝ) ≤ z r} := by
    ext r
    simp only [mem_iUnion, mem_ofPred, exists_prop]
    constructor
    · intro h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact ⟨q, hq, hq'.le⟩
    · exact fun ⟨q, hq, hq'⟩ => hq.trans_le hq'
  rw [eq]
  exact .iUnion fun q => .iUnion fun h => hz q (ha.trans_lt h)

lemma lt_add (hz : ∀ t : ℝ, D.HasEvent {r | t ≤ z r})
    (hw : ∀ t : ℝ, D.HasEvent {r | t ≤ w r}) (a : ℝ) :
    D.HasEvent {r | a < z r + w r} := by
  have eq : {r | a < z r + w r} =
      ⋃ q : ℚ, ⋃ p : ℚ, ⋃ (_ : a < (q : ℝ) + p),
        {r | (q : ℝ) ≤ z r} ∩ {r | (p : ℝ) ≤ w r} := by
    ext r
    simp only [mem_iUnion, mem_ofPred, mem_inter_iff, exists_prop]
    constructor
    · intro h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr h)
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show a - q < w r by linarith)
      exact ⟨q, p, by linarith, hq'.le, hp'.le⟩
    · exact fun ⟨_, _, h, hq, hp⟩ => h.trans_le (add_le_add hq hp)
  rw [eq]
  exact .iUnion fun q => .iUnion fun p => .iUnion fun _ => (hz q).inter (hw p)

end Prechart.HasEvent

namespace EventChart

variable [IsFiniteMeasure μ]

lemma exists_score_strict [CutTheory X] (hlo : C.lo = ⊥)
    (h0 : ∀ᵐ r ∂μ, 0 ≤ z r)
    (hz : ∃ b, ∀ᵐ r ∂μ, z r ≤ b)
    (he : ∀ t : ℝ, 0 < t → C.HasEvent {r | t < z r}) :
    ∃ f, C.Score z f :=
  exists_score hlo h0 hz (Prechart.HasEvent.le_of_lt he)


namespace Score

/-- Integrate a weighted layer formula. -/
lemma layer_cake (h : C.Score z f) (hw : Integrable w μ) {l : ℝ → ℝ}
    (hl : ∀ t : ℝ, t ≤ 0 → l t = 0)
    (hu : ∀ t : ℝ, 0 < t → l t = C.scale * ∫ r, {r | t ≤ z r}.indicator w r ∂μ) :
    ∫ t, l t = C.scale * ∫ r, z r * w r ∂μ := by
  let K (r : Ω) (t : ℝ) := (Ioc 0 (z r)).indicator (fun _ => w r) t
  let R : Set (Ω × ℝ) := {s | s.2 ∈ Ioc 0 (z s.1)}
  have hR : NullMeasurableSet R (μ.prod volume) :=
    (nullMeasurableSet_lt aemeasurable_const measurable_snd.aemeasurable).inter
      (nullMeasurableSet_le measurable_snd.aemeasurable
        (h.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod volume) := by
    have he : Function.uncurry K = R.indicator (w ∘ Prod.fst) := by
      rfl
    rw [he]
    exact (hw.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).aestronglyMeasurable.indicator₀ hR
  have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun r => ?_, ?_⟩
    · change Integrable ((Ioc 0 (z r)).indicator (fun _ => w r)) volume
      rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn]
      exact integrable_const _
    · refine (hw.norm.bdd_mul h.aemeasurable.aestronglyMeasurable
        h.norm_bounded.choose_spec).congr ?_
      filter_upwards [h.ae_nonneg] with r hr
      simp only [Function.uncurry, K, norm_indicator_eq_indicator_norm]
      rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr]
  have hr : (∫ r, ∫ t, K r t ∂volume ∂μ) = ∫ r, z r * w r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.ae_nonneg] with r hr
    dsimp only [K]
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr]
  rw [← hr, integral_integral_swap hK, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change l t = C.scale * ∫ r, K r t ∂μ
  rcases le_or_gt t 0 with ht | ht
  · simp [hl t ht, K, Set.indicator, not_lt.mpr ht]
  rw [hu t ht]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : t ≤ z r <;> simp [K, ht, hr]

lemma len_eq (h : C.Score z f) : len f = C.scale * ∫ r, z r ∂μ := by
  have q := h.layer_cake (l := tailLen (cut f)) (integrable_const 1)
  simp only [mul_one] at q
  rw [len_eq_cut]
  refine q (fun t ht => ?_) fun t ht => ?_
  · rw [tailLen, h.cut_nonpos ht, ite_eq_left ht]
    exact sub_self _
  · rw [tailLen, ite_eq_right (not_le.mpr ht), sub_zero, (h.has_cut ht).len_eq,
      integral_indicator₀ (h.has_cut ht).nullMeasurable, setIntegral_const,
      smul_eq_mul, mul_one, h.lo_bot, len_bot, zero_add]

variable [CutTheory X] [ScoreTheory X]

lemma pair_ind_eq (h : C.Score z f) {A x} (hx : C.Has A x) :
    pair f (ind x) = C.scale * ∫ r, A.indicator z r ∂μ := by
  have em (r) : A.indicator z r = z r * A.indicator (fun _ => 1) r := by
    by_cases hr : r ∈ A <;> simp [hr]
  simp_rw [em]
  rw [← integral_layer_pair]
  refine h.layer_cake ((integrable_const _).indicator₀ hx.nullMeasurable)
    (fun t ht => ?_) fun t ht => ?_
  · rw [layer, h.cut_nonpos ht, ite_eq_left ht, sub_self]
  · have g := (h.has_cut ht).inter hx
    simp only [layer, ite_eq_right (not_le.mpr ht), sub_zero, indicator_indicator]
    rw [pair_ind, g.len_eq, integral_indicator₀ g.nullMeasurable, setIntegral_const,
      smul_eq_mul, mul_one, h.lo_bot, len_bot, zero_add]

lemma pair_eq (h : C.Score z f) (i : C.Score w g) :
    pair f g = C.scale * ∫ r, z r * w r ∂μ := by
  rw [← integral_layer_pair]
  refine h.layer_cake i.integrable (fun t ht => ?_) fun t ht => ?_
  · rw [layer, h.cut_nonpos ht, ite_eq_left ht, sub_self]
  · simp only [layer, ite_eq_right (not_le.mpr ht), sub_zero]
    rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm, i.pair_ind_eq (h.has_cut ht)]


lemma size_sq (h : C.Score z f) : size f ^ 2 = C.scale * ∫ r, (z r)^2 ∂μ := by
  simpa only [sq, pair_self] using h.pair_eq h

lemma dist_sq (h : C.Score z f) (i : C.Score w g) :
    dist f g ^ 2 = C.scale * ∫ r, (z r - w r)^2 ∂μ := by
  rw [dist_sq_eq, h.size_sq, i.size_sq, h.pair_eq i]
  have alg (x y : ℝ) : (x - y)^2 = x*x + y*y - 2 * (x*y) := by ring
  simp_rw [alg, sq]
  rw [integral_sub (f := fun r => z r * z r + w r * w r)
    ((h.integrable_mul h).add (i.integrable_mul i))
    ((h.integrable_mul i).const_mul 2),
    integral_add (h.integrable_mul h) (i.integrable_mul i),
    integral_const_mul]
  ring

lemma add (h : C.Score z f) (i : C.Score w g) :
    C.Score (fun r => z r + w r) (cadd f g) := by
  have he : ∃ k, C.Score (fun r => z r + w r) k := by
    obtain ⟨b, hb⟩ := h.bounded
    obtain ⟨c, hc⟩ := i.bounded
    exact exists_score_strict h.lo_bot
      ((h.ae_nonneg.and i.ae_nonneg).mono fun _ hx => add_nonneg hx.1 hx.2)
      ⟨b+c, (hb.and hc).mono fun _ hx => add_le_add hx.1 hx.2⟩
      (fun t _ => Prechart.HasEvent.lt_add h.hasEvent i.hasEvent t)
  obtain ⟨k, hk⟩ := he
  have pair_add {l v} (j : C.Score v l) : pair l k = pair l f + pair l g := by
    rw [j.pair_eq hk, j.pair_eq h, j.pair_eq i]
    simp_rw [mul_add]
    rw [integral_add (j.integrable_mul h) (j.integrable_mul i), mul_add]
  have eq : k = cadd f g := by
    apply eq_cadd
    rw [← pair_self k, pair_add hk, OAI.NumberTheory.HeckeWeil.AR.pair_comm k f, OAI.NumberTheory.HeckeWeil.AR.pair_comm k g,
      pair_add h, pair_add i, OAI.NumberTheory.HeckeWeil.AR.pair_comm g f, pair_self, pair_self]
    exact le_of_eq (by ring)
  exact eq ▸ hk

end Score

lemma scores_flat [CutTheory X] [ScoreTheory X] (hlo : C.lo = ⊥) :
    ConeFlat {x | ∃ z, C.Score z x} where
  zero_mem := ⟨_, Score.zero hlo⟩
  dil_mem := by
    rintro x ⟨z, h⟩ t
    rw [← dil_max_zero t]
    exact ⟨_, h.dil (le_max_right ..)⟩
  cadd_mem := by
    rintro x y ⟨z, h⟩ ⟨w, i⟩
    exact ⟨_, h.add i⟩
  linear := by
    rintro _ _ _ ⟨z, h⟩ ⟨w, i⟩ ⟨v, j⟩
    rw [(h.add i).pair_eq j, h.pair_eq j, i.pair_eq j]
    simp_rw [add_mul]
    rw [integral_add (h.integrable_mul j) (i.integrable_mul j), mul_add]

end EventChart
end OAI.NumberTheory.BSD.RADCOM
end
end
