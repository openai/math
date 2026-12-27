module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore

/-!
# Contact kernel

Packaging the product-integrand. Integral bounds, a.e. transfer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter

lemma MeasureTheory.Measure.map_apply_continuous {A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] [SigmaCompactSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
    {μ : Measure A} [Measure.OuterRegular μ]
    {f : A → B} (hf : Continuous f) (s : Set B) :
    μ.map f s = μ (f ⁻¹' s) := by
  refine le_antisymm ?_ (Measure.le_map_apply hf.measurable.aemeasurable _)
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro r hr
  obtain ⟨U, hU, ho, hμ⟩ := (f ⁻¹' s).exists_isOpen_lt_of_lt r hr
  have hs : s ⊆ (f '' Uᶜ)ᶜ := by
    rintro _ hx ⟨x, hxU, rfl⟩
    exact hxU (hU hx)
  have hm : MeasurableSet (f '' Uᶜ) := by
    obtain ⟨K, hk, he⟩ := SigmaCompactSpace.exists_compact_covering (X := A)
    rw [← univ_inter Uᶜ, ← he, iUnion_inter, image_iUnion]
    exact MeasurableSet.iUnion fun n => (((hk n).inter_right ho.isClosed_compl).image hf).measurableSet
  refine (measure_mono hs).trans ?_
  rw [Measure.map_apply hf.measurable hm.compl]
  refine le_trans (measure_mono ?_) hμ.le
  intro x hx
  exact by_contra fun h => hx ⟨x,h,rfl⟩

namespace BSD.P2

lemma Level.volume_preimage_resTime (F : Level) (s) :
    volume (F.resTime ⁻¹' s) = volume s := by
  have hm : MeasurePreserving F.resTime :=
    TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res
  rw [← MeasureTheory.Measure.map_apply_continuous F.continuous_resTime, hm.map_eq]

lemma Level.ae_resTime (F : Level) (P : F.Time → Prop) :
    (∀ᵐ x, P (F.resTime x)) ↔ ∀ᵐ x, P x := by
  rw [ae_iff, ae_iff, ← F.volume_preimage_resTime {x | ¬P x}]
  rfl

variable {F : Level} {p q P Q : Profile}

lemma Profile.AtLevel.ae_down_iff (hp : p.AtLevel F) (hq : q.AtLevel F) (R : ℝ → ℝ → Prop) :
    (∀ᵐ x, R (p.down F x) (q.down F x)) ↔ ∀ᵐ x, R (p x) (q x) := by
  rw [← F.ae_resTime]
  simp only [hp.down_resTime, hq.down_resTime]

namespace Displacement

noncomputable def kernel (F : Level) (p q : Profile) (z : F.Time × F.Time) : ℝ :=
  z.1.R * p.down F z.1 * q.down F (z.1*z.2)

lemma kernel_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (z : F.Time × F.Time) :
    0 ≤ kernel F p q z :=
  mul_nonneg (mul_nonneg z.1.R_pos.le (hp _)) (hq _)

lemma measurable_kernel (F : Level) (p q) : Measurable (kernel F p q) := by
  unfold kernel
  fun_prop

variable {μ : Measure F.Time} [SFinite μ]

lemma quasiMeasurePreserving_mul_right_prod :
    Measure.QuasiMeasurePreserving (fun z => z.1 * z.2) (volume.prod μ) volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_mul_prod volume μ).quasiMeasurePreserving

lemma kernel_mono (hp : p.AtLevel F) (hq : q.AtLevel F)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hP : P.AtLevel F) (hQ : Q.AtLevel F)
    (hle : ∀ᵐ x, p x ≤ P x) (hle' : ∀ᵐ x, q x ≤ Q x) :
    kernel F p q ≤ᵐ[volume.prod μ] kernel F P Q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((hp.ae_down_iff hP (· ≤ ·)).mpr hle),
    quasiMeasurePreserving_mul_right_prod.ae ((hq.ae_down_iff hQ (· ≤ ·)).mpr hle')] with z h h'
  exact mul_le_mul (mul_le_mul_of_nonneg_left h z.1.R_pos.le) h' (hq0 _)
    (mul_nonneg z.1.R_pos.le ((hp0 _).trans h))

lemma integral_kernel_gamma (w : Place F)
    (hi : Integrable (kernel F p q) (volume.prod (gamma F w))) :
    F.mass w * (∫ z, kernel F p q z ∂volume.prod (gamma F w)) = seamContact F w p q := by
  rw [seamContact, integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [kernel, potential, integral_const_mul]
  ring

lemma integrable_potential_gamma (w : Place F)
    (hi : Integrable (kernel F p q) (volume.prod (gamma F w))) :
    Integrable (fun x => p.down F x * potential F w q x) := by
  refine hi.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  simp only [kernel, potential, integral_const_mul]
  ring

variable {s : Set F.Time} {C : ℝ}

private lemma indicator_eq (hl : p.AtLevel F) (hs : MeasurableSet s) :
    (∫ z, p.down F z.1 * s.indicator (fun _ => C) z.2 ∂volume.prod μ) =
      p.mu * (C * μ.real s) := by
  rw [integral_prod_mul, integral_indicator hs, setIntegral_const, hl.mu_eq,
    smul_eq_mul, mul_comm _ C]

lemma integral_kernel_lower (hl : p.AtLevel F) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Integrable (kernel F p q) (volume.prod μ))
    (hs : MeasurableSet s) (ht : μ s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, C ≤ q.down F (x*y) * x.R) :
    p.mu * (C * μ.real s) ≤ ∫ z, kernel F p q z ∂volume.prod μ := by
  rw [← indicator_eq hl hs]
  refine integral_mono ((p.integrable_down F).mul_prod
    ((integrable_indicator_iff hs).mpr (integrableOn_const ht))) hi ?_
  rintro ⟨x,y⟩
  dsimp [kernel]
  by_cases hx : p.down F x = 0
  · simp [hx]
  rw [mul_comm x.R, mul_assoc, mul_comm x.R]
  refine mul_le_mul_of_nonneg_left ?_ (hp _)
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    exact h x hx y hy
  rw [indicator_of_notMem hy]
  exact mul_nonneg (hq _) x.R_pos.le

lemma integral_kernel_upper (hl : p.AtLevel F) (hp : 0 ≤ p)
    (hi : Integrable (kernel F p q) (volume.prod μ))
    (hs : MeasurableSet s) (ht : μ s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, q.down F (x*y) * x.R ≤ C)
    (h' : ∀ x, p.down F x ≠ 0 → ∀ y, q.down F (x*y) ≠ 0 → y ∈ s) :
    (∫ z, kernel F p q z ∂volume.prod μ) ≤ p.mu * (C * μ.real s) := by
  rw [← indicator_eq hl hs]
  refine integral_mono hi ((p.integrable_down F).mul_prod
    ((integrable_indicator_iff hs).mpr (integrableOn_const ht))) ?_
  rintro ⟨x,y⟩
  dsimp [kernel]
  by_cases hx : p.down F x = 0
  · simp [hx]
  rw [mul_comm x.R, mul_assoc, mul_comm x.R]
  refine mul_le_mul_of_nonneg_left ?_ (hp _)
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    exact h x hx y hy
  rw [indicator_of_notMem hy,
    show q.down F (x*y) = 0 from not_ne_iff.mp (mt (h' x hx y) hy), zero_mul]

lemma prod_gammaTotal (F : Level) (ρ : Measure F.Time) :
    ρ.prod (gammaTotal F) =
      Measure.sum (fun w ↦ ENNReal.ofReal (F.mass w) • ρ.prod (gamma F w)) := by
  rw [gammaTotal, Measure.prod_sum_right]
  simp_rw [Measure.prod_smul_right]

lemma integrable_prod_gamma {f : F.Time × F.Time → ℝ}
    (hi : Integrable f (volume.prod (gammaTotal F))) (w : Place F) :
    Integrable f (volume.prod (gamma F w)) := by
  rw [prod_gammaTotal] at hi
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (F.mass_pos w)).ne'
    ENNReal.ofReal_ne_top).mp (hi.mono_measure (Measure.le_sum
      (fun v => ENNReal.ofReal (F.mass v) • volume.prod (gamma F v)) w))

lemma hasSum_seamContact (hi : Integrable (kernel F p q) (volume.prod (gammaTotal F))) :
    HasSum (fun w => seamContact F w p q) (∫ z, kernel F p q z ∂volume.prod (gammaTotal F)) := by
  have hw (w : Place F) := integral_kernel_gamma w (integrable_prod_gamma hi w)
  rw [prod_gammaTotal] at hi ⊢
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (F.mass_pos _).le, smul_eq_mul, hw]
    using hasSum_integral_measure hi

lemma lintegral_kernel_gamma_symm (w : Place F) (p q) :
    (∫⁻ z, ENNReal.ofReal (kernel F p q z) ∂volume.prod (gamma F w)) =
      ∫⁻ z, ENNReal.ofReal (kernel F q p z) ∂volume.prod (gamma F w) := by
  rw [lintegral_prod_symm _ (measurable_kernel F p q).ennreal_ofReal.aemeasurable,
    lintegral_prod_symm _ (measurable_kernel F q p).ennreal_ofReal.aemeasurable,
    ← lintegral_gamma_inv F w (measurable_kernel F p q).ennreal_ofReal.lintegral_prod_left]
  apply lintegral_congr
  intro y
  rw [← lintegral_mul_right_eq_self _ y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (TimeType.R_pos _).le]
  congr 1
  dsimp [kernel]
  have he : y⁻¹.R * (x*y).R = x.R := by
    rw [mul_comm, ← TimeType.mul_R, mul_inv_cancel_right]
  rw [mul_inv_cancel_right, ← mul_assoc, ← mul_assoc, he, mul_right_comm]

lemma seamContact_comm (w : Place F) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Integrable (kernel F p q) (volume.prod (gamma F w)))
    (hi' : Integrable (kernel F q p) (volume.prod (gamma F w))) :
    seamContact F w p q = seamContact F w q p := by
  rw [← integral_kernel_gamma w hi, ← integral_kernel_gamma w hi',
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (kernel_nonneg hp hq)) hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (kernel_nonneg hq hp)) hi'.aestronglyMeasurable,
    lintegral_kernel_gamma_symm]

variable {ι : Type*} {l : Filter ι} {ps qs : ι → Profile}
open Topology

lemma ae_tendsto_kernel
    (hp : p.AtLevel F) (hq : q.AtLevel F)
    (hps : ∀ᶠ i in l, (ps i).AtLevel F) (hqs : ∀ᶠ i in l, (qs i).AtLevel F)
    (tp : ∀ᵐ x, Tendsto (fun i => ps i x) l (𝓝 (p x)))
    (tq : ∀ᵐ x, Tendsto (fun i => qs i x) l (𝓝 (q x))) :
    ∀ᵐ z ∂volume.prod μ, Tendsto (fun i => kernel F (ps i) (qs i) z) l (𝓝 (kernel F p q z)) := by
  have tx {p : Profile} {ps : ι → Profile}
      (hp : p.AtLevel F) (hps : ∀ᶠ i in l, (ps i).AtLevel F)
      (tp : ∀ᵐ x, Tendsto (fun i => ps i x) l (𝓝 (p x))) :
      ∀ᵐ x, Tendsto (fun i => (ps i).down F x) l (𝓝 (p.down F x)) := by
    rw [← F.ae_resTime]
    filter_upwards [tp] with x hx
    rw [hp.down_resTime]
    refine hx.congr' ?_
    filter_upwards [hps] with i hi using (hi.down_resTime x).symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (tx hp hps tp),
    quasiMeasurePreserving_mul_right_prod.ae (tx hq hqs tq)] with z hz hz'
  exact (tendsto_const_nhds.mul hz).mul hz'

lemma tendsto_integral_kernel [l.IsCountablyGenerated]
    (hp : p.AtLevel F) (hq : q.AtLevel F)
    (hP : P.AtLevel F) (hQ : Q.AtLevel F) (hi : Integrable (kernel F P Q) (volume.prod μ))
    (hps : ∀ᶠ i in l, (ps i).AtLevel F ∧ 0 ≤ ps i ∧ ∀ᵐ x, ps i x ≤ P x)
    (hqs : ∀ᶠ i in l, (qs i).AtLevel F ∧ 0 ≤ qs i ∧ ∀ᵐ x, qs i x ≤ Q x)
    (tp : ∀ᵐ x, Tendsto (fun i => ps i x) l (𝓝 (p x)))
    (tq : ∀ᵐ x, Tendsto (fun i => qs i x) l (𝓝 (q x))) :
    Tendsto (fun i => ∫ z, kernel F (ps i) (qs i) z ∂volume.prod μ) l
      (𝓝 (∫ z, kernel F p q z ∂volume.prod μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => (measurable_kernel ..).aestronglyMeasurable)
    ?_ hi (ae_tendsto_kernel hp hq (hps.mono fun _ => And.left) (hqs.mono fun _ => And.left) tp tq)
  filter_upwards [hps, hqs] with i pi qi
  filter_upwards [kernel_mono pi.1 qi.1 pi.2.1 qi.2.1 hP hQ pi.2.2 qi.2.2] with z hz
  rwa [Real.norm_of_nonneg (kernel_nonneg pi.2.1 qi.2.1 z)]

end Displacement
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
