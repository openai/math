module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandCost
import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.TimeCorrBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.RootDiscrMono

/-!
# Further bounds

* Uniform asymptotic for the band rate.
* Archimedean chord nonnegativity on profile tracks. Thus archimedean cost
  is subadditive under splitting the colors. Applies to the price intercept:
  band upper bound also holds with any set of colors.
-/

public section

open Real Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands

lemma bandArch_tendsto (β : ℝ) :
    Tendsto (fun ℓ => bandArch β ℓ - log (1 / ℓ)) (𝓝[>] 0)
      (𝓝 (1 + log 2 - log (4 * π) - eulerMascheroniConstant)) := by
  have hs : Tendsto (fun z => sinh z / z) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hl : Tendsto (fun z => log (cosh z) / z) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_inv_mul] using
      ((hasDerivAt_cosh 0).log (cosh_pos _).ne').tendsto_slope_zero_right
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto cosh (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto 0).comp hz
  have hu : Tendsto (fun ℓ : ℝ => ℓ/2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hz.div_const 2, eventually_mem_nhdsWithin.mono fun x hx => half_pos (show 0 < x from hx)⟩
  have hg := (((hl.const_mul β).const_add 1).mul (hc.div hs one_ne_zero)).sub (hs.log one_ne_zero)
  have h := (((hg.add_const (log 2)).sub (hz.const_mul β)).sub_const
    (log (4 * π))).sub_const eulerMascheroniConstant
  simp only [mul_zero, add_zero, div_one, mul_one, log_one, sub_zero] at h
  apply (h.comp hu).congr'
  filter_upwards [eventually_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
  have hu' := half_pos hℓ
  have hsu := sinh_pos_iff.mpr hu'
  dsimp only [Function.comp, bandArch, Pi.div_apply]
  rw [log_div hsu.ne' hu'.ne', log_div hℓ.ne' (by norm_num), one_div, log_inv]
  field_simp
  ring

lemma bandArch_bounded :
    ∃ C, ∀ᶠ ℓ in 𝓝[>] 0, ∀ β ∈ Set.Icc 0 1, |bandArch β ℓ - log (1 / ℓ)| ≤ C := by
  refine ⟨|1 + log 2 - log (4 * π) - eulerMascheroniConstant| + 1, ?_⟩
  filter_upwards [(bandArch_tendsto 0).abs.eventually_le_const (lt_add_one _),
    (bandArch_tendsto 1).abs.eventually_le_const (lt_add_one _)] with ℓ h₀ h₁ β hβ
  have : bandArch β ℓ - log (1 / ℓ) =
      (1-β) * (bandArch 0 ℓ - log (1 / ℓ)) + β * (bandArch 1 ℓ - log (1 / ℓ)) := by
    dsimp only [bandArch]
    ring
  rw [this]
  refine (abs_add_le ..).trans ?_
  have hb := sub_nonneg.mpr hβ.2
  rw [abs_mul, abs_mul, abs_of_nonneg hβ.1, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ hb)
    (mul_le_mul_of_nonneg_left h₁ hβ.1)).trans (le_of_eq (by ring))

open _root_.MeasureTheory _root_.NumberField Set
open scoped BigOperators

lemma archChord_nonneg {f g : ℝ → ℂ} (hf : IsCorrInput f) (hg : IsCorrInput g)
    (h : ∀ x, 0 ≤ (timeCorr f g x).re) : 0 ≤ archChord f g := by
  obtain ⟨C, -, hC⟩ := hf.lip_timeCorr hg
  have hi (μ : ℂ) := archIntegrable_of_compact μ (C := C) (hf.continuous_timeCorr hg).measurable
    (timeCorr_hasCompactSupport hf.hasCompactSupport hg.hasCompactSupport)
    (fun x => by simpa using hC x 0)
  rw [archChord, archDist, archDist, add_sub_add_left_eq_sub, ← integral_sub (hi _) (hi _)]
  refine (integral_re (Integrable.sub (hi 0) (hi 1))).le.trans' ?_
  simp only [Pi.sub_apply, RCLike.re_to_complex]
  refine setIntegral_nonneg measurableSet_Ioi (fun x (hx : 0 < x) => ?_)
  rw [archIntegrand, archIntegrand, ← sub_div, sub_sub_sub_cancel_right, ← sub_mul, mul_div_right_comm]
  convert! mul_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
    (show -(1/2+1) * x ≤ -(1/2+0) * x by linarith))) (sub_nonneg.mpr
      (show exp (-2*x) ≤ 1 by rw [exp_le_one_iff]; linarith))) (h x) using 1
  rw [← Complex.re_ofReal_mul]
  push_cast
  rfl


variable {K : Type} [Field K] [NumberField K]
local notation "G" => Gal(K/ℚ)

lemma TrackGood.chord_nonneg {f : Profile G} (hf : TrackGood f) (g k : G) :
    0 ≤ archChord (track f g) (track f k) := by
  apply archChord_nonneg (hf g) (hf k)
  intro x
  unfold timeCorr track
  simp_rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  apply integral_nonneg; intro y
  apply mul_nonneg <;> exact mul_nonneg (exp_pos _).le (f.nonneg _)

@[simp] lemma archDiag_zero : archDiag K 0 = 0 := by
  have ht : timeCorr 0 0 = fun _ => 0 := by ext1; simp [timeCorr]
  simp [archDiag, ht]


lemma archCost_split (c : G) {f f₁ f₂ : Profile G} (hf : TrackGood f)
    (hp : ∀ g, track f₁ g = track f g ∧ track f₂ g = 0 ∨
               track f₁ g = 0 ∧ track f₂ g = track f g) :
    archCost K c f ≤ archCost K c f₁ + archCost K c f₂ := by
  rw [archCost, archCost, archCost, ← add_div, ← Finset.expect_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.expect_le_expect
  intro g _
  rw [sub_add_sub_comm, ← Finset.expect_add_distrib]
  apply sub_le_sub
  · rcases hp g with h|h <;> simp [h]
  apply Finset.expect_le_expect
  intro σ _
  rcases hp g with h|h <;>
    rcases hp (g * (σ * c * σ⁻¹)) with k|k <;> simp [h, k, hf.chord_nonneg]

@[simp] lemma archCost_zero (c : G) : archCost K c 0 = 0 := by
  have h (g : G) : track 0 g = 0 := by ext1; simp [track]
  simp [archCost, h]


variable [IsGalois ℚ K] {φ : K →+* ℂ}

lemma archCost_colored_le {c : G} (hc : ComplexEmbedding.IsConj φ c)
    (s : Set G) (x : ℝ) {ℓ t : ℝ} (hl : 0 < ℓ) (ht : 0 ≤ t) :
    archCost K c (Profile.colored x (x + ℓ) s t) ≤
      (Profile.colored x (x + ℓ) s t).moment * t * bandRate K ℓ := by
  classical
  let f (s : Set G) := Profile.colored x (x + ℓ) s t
  change archCost K c (f s) ≤ (f s).moment * t * bandRate K ℓ
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
      have : f ∅ = 0 := by ext; simp [f, Profile.colored, Profile.coe_bar]
      simp [this]
  | @insert g s hg _ ih =>
      have he : f (insert g s) = f {g} + f s := by
        ext ⟨a,h⟩
        by_cases hh : h = g <;>
          simp [f, Profile.colored, Profile.coe_bar, indicator, hh, hg]
      conv_rhs => rw [he, Profile.moment_add, add_mul, add_mul]
      have hf : (f (insert g s)).Step := Profile.step_bar _ _ _ _
      refine (archCost_split c hf.trackGood ?_).trans
        (add_le_add (archCost_colored hc g x hl ht).le ih)
      intro k
      by_cases hk : k = g
      · left; constructor <;> ext1 <;> simp [track, f, Profile.colored, Profile.coe_bar,
          indicator, hk, hg]
      · right; constructor <;> ext1 <;> simp [track, f, Profile.colored, Profile.coe_bar,
          indicator, hk]


lemma ArchPrice.le_archCost {c : G} (h : ArchPrice K)
    (hc : ComplexEmbedding.IsConj φ c) {f : Profile G} (hf : TrackGood f) :
    intercept K f ≤ archCost K c f := by
  rw [← h.arch hc hf]
  exact le_add_of_nonneg_right (div_nonneg (tsum_nonneg fun _ =>
    mul_nonneg (Place.weight_pos _).le (overlap_nonneg ..)) (by norm_num))

/-- Intercept bound for any subset of colors. -/
lemma ArchPrice.colored_le (h : ArchPrice K)
    (s : Set G) (x : ℝ) {ℓ t : ℝ} (hl : 0 < ℓ) (ht : 0 ≤ t) :
    intercept K (Profile.colored x (x + ℓ) s t) ≤
      (Profile.colored x (x + ℓ) s t).moment * t * bandRate K ℓ := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  have hs : (Profile.colored x (x + ℓ) s t).Step := Profile.step_bar ..
  exact (h.le_archCost hc hs.trackGood).trans (archCost_colored_le hc s x hl ht)


variable {F : GField}

lemma rate_nonneg (F : GField) {ℓ : ℝ} (hl : 0 < ℓ) (hs : ℓ ≤ 2) : 0 ≤ rate F ℓ :=
  add_nonneg (div_nonneg (log_nonneg (one_le_rootDiscr F)) (by norm_num))
    (mul_nonneg (by norm_num) (log_nonneg ((le_div_iff₀ hl).mpr (by linarith))))

lemma ArchPrice.colored_upper (h : ArchPrice F)
    (s : Set F.G) (x : ℝ) {ℓ t : ℝ} (hl : 0 < ℓ) (hs : ℓ ≤ 1) (ht : 0 ≤ t) :
    intercept F (Profile.colored x (x + ℓ) s t) ≤
      (Profile.colored x (x + ℓ) s t).moment * (t * rate F ℓ) := by
  rw [← mul_assoc]
  exact (h.colored_le s x hl ht).trans (mul_le_mul_of_nonneg_left (bandRate_upper F hl hs)
    (mul_nonneg (Profile.moment_nonneg _) ht))


lemma colored_height_upper (s : Set F.G) (x : ℝ) {ℓ t r w : ℝ}
    (hl : 0 < ℓ) (hs : ℓ ≤ 1) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (ha : 0 < r → 0 < w → ArchPrice F)
    {d : Profile F.G → EReal}
    (h : ∀ f : Profile F.G, f.Step → f.mass < w →
      d f = ((r * (w * f.moment + intercept F f) : ℝ) : EReal))
    (htop : ∀ f : Profile F.G, f.Step → w ≤ f.mass → d f ≤ 0) :
    let f := Profile.colored x (x + ℓ) s t
    d f ≤ ((r * f.moment * (w + t * rate F ℓ) : ℝ) : EReal) := by
  intro f
  have hf : f.Step := Profile.step_bar ..
  rcases lt_or_ge f.mass w with hm|hm
  · rw [h f hf hm, EReal.coe_le_coe_iff]
    rcases hr.eq_or_lt with he|he
    · simp [← he]
    rw [mul_assoc, mul_add f.moment, mul_comm w]
    exact mul_le_mul_of_nonneg_left (by
      gcongr; exact (ha he (f.mass_nonneg.trans_lt hm)).colored_upper s x hl hs ht) hr
  · refine (htop f hf hm).trans (EReal.coe_nonneg.mpr ?_)
    exact mul_nonneg (mul_nonneg hr f.moment_nonneg)
      (add_nonneg hw (mul_nonneg ht (rate_nonneg F hl (by linarith))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
