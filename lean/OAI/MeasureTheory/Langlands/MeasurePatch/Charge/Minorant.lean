module

public import OAI.MeasureTheory.Langlands.MeasurePatch

/-!
# Patching local minorants
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands.MeasurePatch

open _root_.MeasureTheory Set Filter
open scoped Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- Cost on measurable sets. -/
structure Charge (X : Type*) [MeasurableSpace X] where
  value (a : Set X) (ha : MeasurableSet a) : ℝ
  nonneg (a ha) : 0 ≤ value a ha
  add {a b} (ha hb) : a ⊆ b → value a ha + value (b \ a) (hb.diff ha) ≤ value b hb

namespace Charge

variable (c : Charge X)

theorem integral_le {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {z : X → Y} (hz : Measurable z)
    (loc : ∀ x, ∃ s ∈ 𝓝 (z x), ∀ a ha, a ⊆ z ⁻¹' s →
      (∫ w in a, f w ∂μ) ≤ c.value a ha) :
    ∫ w, f w ∂μ ≤ c.value univ .univ := by
  classical
  let v a := if h : MeasurableSet a then c.value a h else 0
  have e a ha : v a = c.value a ha := dite_eq_left ha
  rw [← e]
  refine integral_le_of_local _ ?_ ?_ hf hz (fun x => ?_)
  · intro a ha; rw [e _ ha]; exact c.nonneg a ha
  · intro a b ha hb h; rw [e _ ha, e _ (hb.diff ha), e _ hb]; exact c.add ha hb h
  · obtain ⟨s,hs,h⟩ := loc x
    exact ⟨s,hs,fun a ha sub => (h a ha sub).trans (e a ha).ge⟩

/-- Minorization theorem. At every point of positive density,
take any strictly smaller positive bound. It suffices to minorize local
cost by the bound times measure, on sets where an arbitrary finite or
countable family of measurable parameters stay near their current values. -/
theorem integral_le_of_minorant {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hm : Measurable f) {z : X → Y} (hz : Measurable z)
    (loc : ∀ x t, 0 < t → t < f x → ∃ s ∈ 𝓝 (z x), ∀ a ha, μ a ≠ ∞ →
      a ⊆ z ⁻¹' s → μ.real a * t ≤ c.value a ha) :
    ∫ w, f w ∂μ ≤ c.value univ .univ := by
  let p x : ℝ := if 0 < f x then 1 else 0
  have hp : Measurable p := Measurable.ite (measurableSet_lt measurable_const hm)
    measurable_const measurable_const
  rw [← one_mul (∫ w, f w ∂μ)]
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[<] (1 : ℝ)) _).mul_const _)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  change r * (∫ w, f w ∂μ) ≤ _
  rw [← integral_const_mul]
  refine c.integral_le (hf.const_mul r) (hz.prodMk (hm.prodMk hp)) fun x => ?_
  by_cases hx : 0 < f x
  · have lt : r * f x < f x := mul_lt_of_lt_one_left hx hr.2
    obtain ⟨t,ht,tlt⟩ := exists_between lt
    have tpos := (mul_pos hr.1 hx).trans ht
    obtain ⟨s,hs,h⟩ := loc x t tpos tlt
    have t' : f x < t/r := (lt_div_iff₀' hr.1).mpr ht
    refine ⟨s ×ˢ (Ioo t (t/r) ×ˢ univ),
      prod_mem_nhds hs (prod_mem_nhds (Ioo_mem_nhds tlt t') univ_mem), fun a ha sub => ?_⟩
    have fin : μ a ≠ ∞ := (lt_of_le_of_lt (measure_mono (fun _ hy => (sub hy).2.1.1))
      (hf.measure_gt_lt_top tpos)).ne
    refine le_trans ?_ (h a ha fin (fun _ hy => (sub hy).1))
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (hf.const_mul r).integrableOn (integrableOn_const fin)
      ha (fun _ hy => ((lt_div_iff₀' hr.1).mp (sub hy).2.1.2).le)
  · have hx' : p x < 1 := by simp [p,hx]
    refine ⟨univ ×ˢ (univ ×ˢ Iio 1),
      prod_mem_nhds univ_mem (prod_mem_nhds univ_mem (Iio_mem_nhds hx')), fun a ha sub => ?_⟩
    refine le_trans (setIntegral_nonpos ha fun y hy => ?_) (c.nonneg a ha)
    apply mul_nonpos_of_nonneg_of_nonpos hr.1.le
    have hp' : p y < 1 := (sub hy).2.2
    by_contra! he
    simp [p, he] at hp'

end Charge
end OAI.MeasureTheory.Langlands.MeasurePatch
