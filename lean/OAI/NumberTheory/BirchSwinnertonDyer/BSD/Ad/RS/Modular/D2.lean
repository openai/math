module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.ModularCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Regular

/-! # Squared distance functional on finite-period pairs

The distance field should have a finite-index period and be bounded and
continuous (`Near`); the two fields themselves need not be periodic
or bounded. In particular applies to a pair of regular fields.

We integrate its square against hyperbolic area, normalizing as in
`arena.total` (i.e. dividing by level index, but not dividing by area).
Also prove area and density formulas at the ends.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular
open scoped UpperHalfPlane MatrixGroups

theorem period_area (K : Subgroup group) : IsPeriodM K (volume : Measure ℍ) :=
  isPeriodM_iff.mpr fun γ _ ↦ ⟨(measurePreserving_SL γ.val).measurable.aemeasurable,
    (measurePreserving_SL γ.val).map_eq⟩

theorem finPeriod_area : FinPeriodM group (volume : Measure ℍ) :=
  (period_area ⊤).finPeriod

variable {h : ℝ} {K : Subgroup group} [K.FiniteIndex]

theorem lintegral_tube (i : arena.Cusp) (γ : group) {s : Set ℂ}
    (hs : MeasurableSet s) (hp : ∀ z ∈ s, 0 < z.im) (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in (fun w ↦ γ • arena.tube i w) '' s, F z =
      ∫⁻ w in s, ENNReal.ofReal ((w.im ^ 2)⁻¹) * F (γ • arena.tube i w) := by
  let g := γ.val * frame i
  have he : EqOn (fun w ↦ γ • arena.tube i w) ((g • ·) ∘ chart) s := by
    intro w hw
    have ht := law.tube i (chart w)
    rw [coe_chart_apply (hp w hw)] at ht
    simp only [Function.comp_apply, g, mul_smul, ht]
    rfl
  rw [he.image_eq, image_comp, ← (measurePreserving_SL g).setLIntegral_comp_emb (measEmbedding_SL g),
    lintegral_chart hs (fun w hw ↦ chart_mem.mpr (hp w hw))]
  exact setLIntegral_congr_fun hs (fun w hw ↦ congrArg (_ * F ·) (he hw).symm)

theorem lintegral_tail (hh : 2 ≤ h) (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in arena.fundK K ∩ arena.tail h, F z =
      ∑' q : group ⧸ K, ∑' i, ∫⁻ w in arena.strip i h, ENNReal.ofReal ((w.im ^ 2)⁻¹) *
        F (q.out • arena.tube i w) := by
  rw [← withDensity_apply', arena.measure_tail _ _ (by rw [law.bottom]; linarith)]
  refine tsum_congr fun q ↦ tsum_congr fun i ↦ ?_
  rw [withDensity_apply', lintegral_tube _ _ (arena.measurable_strip i)
    (fun _ hw ↦ lt_trans (by linarith) hw.1)]

theorem area_tail (hh : 2 ≤ h) :
    volume (arena.fundK K ∩ arena.tail h) =
      K.index * Nat.card arena.Cusp * ENNReal.ofReal (6 / h) := by
  have he := lintegral_tail (K:=K) hh (fun _ ↦ 1)
  simp_rw [setLIntegral_const, one_mul, mul_one, Arena.strip, law.width, area_strip _ (by linarith),
    Arena.tsum_quot_const] at he
  let := Fintype.ofFinite arena.Cusp
  rw [he, tsum_fintype, Nat.card_eq_fintype_card]
  simp [mul_assoc]

theorem area_fundK_lt_top (K : Subgroup group) [K.FiniteIndex] :
    volume (arena.fundK K) < ∞ := by
  rw [← measure_inter_add_sdiff _ (arena.open_tail (h:=2) (by rw [law.bottom]; norm_num)).measurableSet,
    area_tail le_rfl]
  exact ENNReal.add_lt_top.mpr ⟨by finiteness, (measure_mono subset_closure).trans_lt
    ((arena.compact_fundK K 2).measure_lt_top)⟩

theorem area_lt_top : arena.total volume < ∞ :=
  (arena.total_lt_top (period_area ⊤)).mpr (area_fundK_lt_top _)

theorem area_fund_lt_top : volume arena.fund < ∞ := by
  rw [← arena.total_eq_fund (period_area _)]
  exact area_lt_top

/-- Area normalization. -/
def area : ℝ := (arena.total volume).toReal

theorem area_pos : 0 < area := ENNReal.toReal_pos
  (mt (arena.total_zero_iff finPeriod_area).mp (NeZero.ne _)) area_lt_top.ne

theorem area_eq_fund : area = volume.real arena.fund := by
  rw [area, arena.total_eq_fund (period_area ⊤)]
  rfl

theorem area_eq (K : Subgroup group) [K.FiniteIndex] [K.Normal] :
    area = volume.real (arena.fundK K) / K.index :=
  arena.toReal_total (period_area K)

variable {M N : Type*} [MetricSpace M] [MetricSpace N] {f g : ℍ → M} {L : ℝ≥0}

theorem dir_total_le (hl : LipschitzWith L f) (hp : FinPeriodM group ((dir M).mass f)) :
    arena.total ((dir M).mass f) ≤ (L:ℝ≥0∞) ^ 2 * arena.total volume := by
  rw [← arena.total_smul finPeriod_area]
  exact arena.total_mono hp (finPeriod_area.smul _) (dir_le_area hl)

theorem reg_lip (hl : LipschitzWith L f) (hp : FinPeriod group f)
    (hb : Bornology.IsBounded (range f)) : arena.Reg f :=
  ⟨fun _ ↦ niceAt_iff_lipAt.mpr hl.lipAt, hb, hp, (dir_total_le hl (hp.mass arena _)).trans_lt
    (ENNReal.mul_lt_top (by simp) area_lt_top)⟩

theorem d2measure_apply (f g : ℍ → M) (s : Set ℍ) :
    d2measure f g s = ∫⁻ z in s, ENNReal.ofReal (dist (f z) (g z) ^ 2) :=
  withDensity_apply' _ _

theorem d2measure_tail (f g : ℍ → M) (hh : 2 ≤ h) :
    d2measure f g (arena.fundK K ∩ arena.tail h) =
      ∑' q : group ⧸ K, ∑' i, ∫⁻ w in arena.strip i h,
        ENNReal.ofReal (dist (f (q.out • arena.tube i w)) (g (q.out • arena.tube i w)) ^ 2 / w.im ^ 2) := by
  rw [d2measure_apply, lintegral_tail hh]
  simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]

omit [K.FiniteIndex] in
theorem period_d2measure (hp : IsPeriod K (fun z ↦ dist (f z) (g z))) :
    IsPeriodM K (d2measure f g) := by
  rw [isPeriodM_iff]
  intro γ hγ
  have hm : MeasurePreserving (γ • ·) volume volume := measurePreserving_SL γ.val
  refine ⟨hm.measurable.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hm.measurable hs, d2measure_apply, d2measure_apply]
  refine Eq.trans ?_ (hm.setLIntegral_comp_preimage_emb (measEmbedding_SL γ.val) _ s)
  exact lintegral_congr fun z ↦ congrArg (fun d ↦ ENNReal.ofReal (d ^ 2)) (hp γ hγ z).symm

theorem d2measure_real (hc : Continuous (fun z ↦ dist (f z) (g z))) (s : Set ℍ) :
    (d2measure f g).real s = ∫ z in s, dist (f z) (g z) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((hc.pow 2).aestronglyMeasurable), measureReal_def, d2measure_apply]

theorem d2sq_eq [K.Normal] (hc : Continuous (fun z ↦ dist (f z) (g z)))
    (hp : IsPeriod K (fun z ↦ dist (f z) (g z))) :
    d2sq f g = (∫ z in arena.fundK K, dist (f z) (g z) ^ 2) / K.index := by
  rw [d2sq, arena.toReal_total (period_d2measure hp), d2measure_real hc]

theorem d2sq_eq_fund (hc : Continuous (fun z ↦ dist (f z) (g z)))
    (hp : IsPeriod (⊤ : Subgroup group) (fun z ↦ dist (f z) (g z))) :
    d2sq f g = ∫ z in arena.fund, dist (f z) (g z) ^ 2 := by
  rw [d2sq, arena.total_eq_fund (period_d2measure hp)]
  exact d2measure_real hc _

theorem d2measure_le_area (s : Set ℍ) (hs : MeasurableSet s) {D : ℝ}
    (h : ∀ z ∈ s, dist (f z) (g z) ≤ D) :
    d2measure f g s ≤ ENNReal.ofReal (D^2) * volume s := by
  rw [d2measure_apply, ← setLIntegral_const]
  exact setLIntegral_mono' hs (fun z hz ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (h z hz) 2))

theorem d2sq_nonneg (f g : ℍ → M) : 0 ≤ d2sq f g := ENNReal.toReal_nonneg

theorem d2sq_congr {f' g' : ℍ → N} (h : ∀ z, dist (f z) (g z) = dist (f' z) (g' z)) :
    d2sq f g = d2sq f' g' := by simp_rw [d2sq, d2measure, h]

theorem d2sq_comm (f g : ℍ → M) : d2sq f g = d2sq g f :=
  d2sq_congr (fun _ ↦ dist_comm ..)

@[simp] theorem d2sq_self (f : ℍ → M) : d2sq f f = 0 := by
  have he : d2measure f f = 0 := by ext; simp [d2measure_apply]
  simp [d2sq, he]

structure Near (f g : ℍ → M) : Prop where
  cont : Continuous (fun z ↦ dist (f z) (g z))
  per : FinPeriod group (fun z ↦ dist (f z) (g z))
  bound : ∃ D, ∀ z, dist (f z) (g z) ≤ D

theorem near (hf : arena.Reg f) (hg : arena.Reg g) : Near f g where
  cont := continuous_of_nice (hf.dist hg).nice
  per := (hf.dist hg).per
  bound := by
    obtain ⟨D,hD⟩ := (hf.dist hg).bound.bddAbove
    exact ⟨_,fun z ↦ hD (mem_range_self z)⟩

namespace Near

theorem symm (hn : Near f g) : Near g f := by
  obtain ⟨hc,hp,hb⟩ := hn
  exact ⟨by simpa only [dist_comm] using hc, by simpa only [dist_comm] using hp,
    by simpa only [dist_comm] using hb⟩

theorem finite_on (hn : Near f g) {s : Set ℍ} (hs : volume s < ∞) :
    d2measure f g s < ∞ := by
  obtain ⟨D,hD⟩ := hn.bound
  rw [d2measure_apply]
  apply (lintegral_mono (g:=fun _ ↦ ENNReal.ofReal (D^2)) (fun z ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hD z) _))).trans_lt
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

theorem integrable (hn : Near f g) {s : Set ℍ} (hs : volume s < ∞) :
    IntegrableOn (fun z ↦ dist (f z) (g z) ^ 2) s := by
  have ht := hn.finite_on hs
  rw [d2measure_apply] at ht
  exact ⟨(hn.cont.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ht⟩

theorem finite (hn : Near f g) : arena.total (d2measure f g) < ∞ := by
  obtain ⟨K,_,_,hp⟩ := hn.per
  exact (arena.total_lt_top (period_d2measure hp)).mpr (hn.finite_on (area_fundK_lt_top _))

theorem finPeriod (hn : Near f g) : FinPeriodM group (d2measure f g) := by
  obtain ⟨_,_,_,hp⟩ := hn.per
  exact (period_d2measure hp).finPeriod

theorem zero_iff (hn : Near f g) : d2sq f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have he := (arena.total_zero_iff hn.finPeriod).mp ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hn.finite.ne)
  have h0 : d2measure f g univ = 0 := by simp [he]
  rw [d2measure_apply, Measure.restrict_univ, lintegral_eq_zero_iff
    (hn.cont.fun_pow 2).measurable.ennreal_ofReal] at h0
  have : (fun z ↦ dist (f z) (g z)) = fun _ ↦ 0 := by
    apply (Continuous.ae_eq_iff_eq volume hn.cont continuous_const).mp
    filter_upwards [h0] with z hz
    exact sq_eq_zero_iff.mp ((ENNReal.ofReal_eq_zero.mp hz).antisymm (sq_nonneg _))
  exact funext fun z ↦ dist_eq_zero.mp (congrFun this z)

theorem mono (hn : Near f g) {f' g' : ℍ → N} (hn' : Near f' g')
    (h : ∀ z, dist (f z) (g z) ≤ dist (f' z) (g' z)) :
    d2sq f g ≤ d2sq f' g' := by
  apply ENNReal.toReal_mono hn'.finite.ne (arena.total_mono hn.finPeriod hn'.finPeriod ?_)
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [d2measure_apply, d2measure_apply]
  exact lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (h _) _)

theorem le_area (hn : Near f g) {D : ℝ} (h : ∀ z, dist (f z) (g z) ≤ D) :
    d2sq f g ≤ D ^ 2 * area := by
  have hle := arena.total_mono hn.finPeriod (finPeriod_area.smul (ENNReal.ofReal (D^2)))
    (Measure.le_iff.mpr fun s hs ↦ d2measure_le_area s hs (fun _ _ ↦ h _))
  rw [arena.total_smul finPeriod_area] at hle
  have hle' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top area_lt_top).ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hle'

theorem triangle (hfg : Near f g) {k : ℍ → M} (hfk : Near f k) (hgk : Near g k) :
    d2sq f g ≤ 2 * (d2sq f k + d2sq g k) := by
  obtain ⟨K,_,_,hp,hp'⟩ := hfg.per.both (hfk.per.prodMk hgk.per)
  rw [d2sq_eq hfg.cont hp, d2sq_eq hfk.cont (hp'.comp Prod.fst),
    d2sq_eq hgk.cont (hp'.comp Prod.snd), ← add_div, ← mul_div_assoc]
  have hs := area_fundK_lt_top K
  have hi := (hfk.integrable hs).integrable
  have hj := (hgk.integrable hs).integrable
  rw [← integral_add hi hj, ← integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono (hfg.integrable hs)
    ((hi.add hj).const_mul _) (fun z ↦ by
      dsimp
      apply (pow_le_pow_left₀ dist_nonneg (dist_triangle_right (f z) (g z) (k z)) _).trans
      nlinarith [sq_nonneg (dist (f z) (k z) - dist (g z) (k z))])) (by positivity)

end Near

theorem d2sq_triangle {k : ℍ → M} (hf : arena.Reg f) (hg : arena.Reg g) (hk : arena.Reg k) :
    d2sq f g ≤ 2 * (d2sq f k + d2sq g k) :=
  (near hf hg).triangle (near hf hk) (near hg hk)

omit [K.FiniteIndex] in
theorem period_dist (hf : IsPeriod K f) (hg : IsPeriod K g) :
    IsPeriod K (fun z ↦ dist (f z) (g z)) :=
  (hf.prodMk hg).comp (fun p ↦ dist p.1 p.2)

theorem d2sq_mix [CAT0 M] {k : ℍ → M} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hk : arena.Reg k) (hf : arena.Reg f) (hg : arena.Reg g) :
    d2sq k (fun z ↦ mix t (f z) (g z)) ≤
      (1-t) * d2sq k f + t * d2sq k g - t*(1-t)*d2sq f g := by
  obtain ⟨K,_,_,hp,hq⟩ := hk.per.both (hf.per.prodMk hg.per)
  have pf : IsPeriod K f := hq.comp Prod.fst
  have pg : IsPeriod K g := hq.comp Prod.snd
  have hm := near hk (hf.mix hg (.const t))
  rw [d2sq_eq hm.cont (period_dist hp (hq.comp (fun p ↦ mix t p.1 p.2))),
    d2sq_eq (near hk hf).cont (period_dist hp pf),
    d2sq_eq (near hk hg).cont (period_dist hp pg),
    d2sq_eq (near hf hg).cont (period_dist pf pg)]
  simp only [← mul_div_assoc, ← add_div, ← sub_div, ← integral_const_mul]
  have hs := area_fundK_lt_top K
  have h₁ := ((near hk hf).integrable hs).integrable.const_mul (1-t)
  have h₂ := ((near hk hg).integrable hs).integrable.const_mul t
  have h₃ := ((near hf hg).integrable hs).integrable.const_mul (t*(1-t))
  rw [← integral_add' h₁ h₂, ← integral_sub (h₁.add h₂) h₃]
  exact div_le_div_of_nonneg_right (integral_mono (hm.integrable hs)
    ((h₁.add h₂).sub h₃) (fun _ ↦ dist_mix_sq_le ht ..)) (by positivity)

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
