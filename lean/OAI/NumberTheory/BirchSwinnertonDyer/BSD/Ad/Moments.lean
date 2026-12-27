module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak compactness and convergence with moments

Continuous nonnegative cost g on a metric space. Probability measures of expectation
≤ B form a closed set; compact for proper g. Integration of continuous real
functions with sublinear growth w.r.t. g is continuous there.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]

@[expose] def momentBall (g : X → ℝ) (B : ℝ) : Set (ProbabilityMeasure X) :=
  {μ | Integrable g μ ∧ ∫ x, g x ∂μ ≤ B}

variable {f g : X → ℝ} {B : ℝ}

theorem isClosed_momentBall (hg : Continuous g) (h : 0 ≤ g) (B) :
    IsClosed (momentBall g B) := by
  let f (n : ℕ) : BoundedContinuousFunction X ℝ :=
    .mkOfBound ⟨fun x => min (g x) n, hg.min continuous_const⟩ n fun x y => by
      change dist (min (g x) (n : ℝ)) (min (g y) n) ≤ _
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ g x := h x
      have hy : 0 ≤ g y := h y
      grind
  have hf (n x) : 0 ≤ f n x := le_min (h x) (Nat.cast_nonneg _)
  have hball : momentBall g B =
      ⋂ n, {μ : ProbabilityMeasure X | ∫ x, f n x ∂μ ≤ B} := by
    ext μ
    simp only [momentBall, mem_iInter, _root_.Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hi, hl⟩ n
      exact (integral_mono ((f n).integrable _) hi (fun _ => min_le_left ..)).trans hl
    intro hb
    have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B := by
      have hs (x) : ENNReal.ofReal (g x) = ⨆ n, ENNReal.ofReal (f n x) := by
        refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left ..))
        obtain ⟨n, hn⟩ := exists_nat_ge (g x)
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
      simp_rw [hs]
      rw [lintegral_iSup]
      · refine iSup_le fun n => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable _) (Eventually.of_forall (hf n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
      · exact fun n => ((f n).continuous.measurable).ennreal_ofReal
      · exact fun _ _ hn _ => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hn))
    have p : 0 ≤ᵐ[(μ : Measure X)] g := Eventually.of_forall h
    refine ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal p).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae p hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg (hf _)).trans (hb 0)) hlin
  rw [hball]
  exact isClosed_iInter fun _ => isClosed_le
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _) continuous_const

theorem isCompact_momentBall (hg : Continuous g) (h : 0 ≤ g)
    (hc : ∀ r, IsCompact {x | g x ≤ r}) (B) :
    IsCompact (momentBall g B) := by
  rw [← (isClosed_momentBall hg h B).closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' hne
  obtain ⟨r, hr⟩ := exists_gt (max 0 (B / ε.toReal))
  rw [max_lt_iff, div_lt_iff₀ hp] at hr
  refine ⟨_, hc r, ?_⟩
  rintro _ ⟨μ, ⟨hi, hl⟩, rfl⟩
  calc
    (μ : Measure X) {x | g x ≤ r}ᶜ ≤ (μ : Measure X) {x | r ≤ g x} :=
      measure_mono fun x hn => (lt_of_not_ge (show ¬ g x ≤ r from hn)).le
    _ ≤ ε := by
      rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hne]
      apply le_of_mul_le_mul_left _ hr.1
      exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h) hi r).trans
        (hl.trans hr.2.le)

/-- Continuous and sublinear wrt nonnegative g. -/
structure Mild (g f : X → ℝ) : Prop where
  continuous : Continuous f
  bound : ∀ ε : ℝ, 0 < ε → ∃ C, ∀ x, |f x| ≤ C + ε * g x

namespace Mild

omit [MeasurableSpace X] [BorelSpace X] in
theorem neg (hf : Mild g f) : Mild g (-f) :=
  ⟨hf.continuous.neg, fun _ h => by simpa using hf.bound _ h⟩

theorem integrable (hf : Mild g f) {μ : Measure X} [IsFiniteMeasure μ]
    (hi : Integrable g μ) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound _ one_pos
  exact ((integrable_const C).add (hi.const_mul 1)).mono' hf.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hC x)

private theorem half (hg : Continuous g) (h : 0 ≤ g) (hf : Mild g f)
    {μ} (hm : μ ∈ momentBall g B) {a} (ha : a < ∫ x, f x ∂μ) :
    ∀ᶠ ν : ProbabilityMeasure X in 𝓝[momentBall g B] μ, a < ∫ x, f x ∂ν := by
  obtain ⟨ε, he, he'⟩ : ∃ ε : ℝ, 0 < ε ∧ a + ε * B < ∫ x, f x ∂μ := by
    have hl : Tendsto (fun ε : ℝ => a + ε * B) (𝓝[>] 0) (𝓝 a) := by
      simpa using tendsto_const_nhds (x:=a) |>.add
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const B)
    exact ((eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds ha)))).exists
  obtain ⟨C, hc⟩ := hf.bound _ he
  let cost x := f x + (C + ε * g x)
  have cl := isClosed_momentBall (g:=cost)
    (hf.continuous.add (continuous_const.add (continuous_const.mul hg)))
    (fun x => by dsimp [cost]; linarith [(abs_le.mp (hc x)).1]) (a + ε * B + C)
  have mem (ν) (hn : ν ∈ momentBall g B) :
      ν ∈ momentBall cost (a + ε * B + C) ↔
      (∫ x, f x ∂ν) + (C + ε * ∫ x, g x ∂ν) ≤ a + ε * B + C := by
    have h₁ := hf.integrable hn.1
    have h₂ : Integrable (fun x => C + ε * g x) ν := (integrable_const C).add (hn.1.const_mul ε)
    rw [momentBall, _root_.Set.mem_ofPred_eq, and_iff_right (show Integrable cost ν from h₁.add h₂)]
    simp [cost, integral_add h₁ h₂, integral_add (integrable_const _) (hn.1.const_mul ε),
      integral_const_mul]
  have hu : μ ∉ momentBall cost (a + ε * B + C) := by
    rw [mem μ hm]
    have : 0 ≤ ε * ∫ x, g x ∂μ := mul_nonneg he.le (integral_nonneg h)
    linarith
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds hu)] with ν hn hν
  have := not_le.mp ((mem ν hn).not.mp hν)
  linarith [mul_le_mul_of_nonneg_left hn.2 he.le]

theorem continuousOn (hg : Continuous g) (h : 0 ≤ g) (hf : Mild g f) (B) :
    ContinuousOn (fun μ : ProbabilityMeasure X => ∫ x, f x ∂μ) (momentBall g B) := by
  intro μ hm
  refine tendsto_order.2 ⟨fun _ ha => half hg h hf hm ha, fun a ha => ?_⟩
  have : -a < ∫ x, (-f) x ∂μ := by simpa [integral_neg] using ha
  simpa [integral_neg] using half hg h hf.neg hm this

omit [MeasurableSpace X] [BorelSpace X] in
theorem square (hf : Continuous f) (a b : ℝ) (h : ∀ x, |f x| ≤ a + b * |g x|) :
    Mild (fun x => g x ^ 2) f := by
  refine ⟨hf, fun ε he => ⟨a + b ^ 2 / (4*ε), fun x => (h x).trans ?_⟩⟩
  rw [← sq_abs (g x)]
  field_simp
  nlinarith [sq_nonneg (b - 2 * ε * |g x|)]

theorem call (t : ℝ) : Mild (fun x : ℝ => x ^ 2) (fun x => (x - t)⁺) := by
  refine square (by fun_prop) |t| 1 fun x => ?_
  rw [posPart_def]
  grind

end Mild

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

theorem moment_closed (hg : Continuous g) (h : 0 ≤ g)
    (hw : Tendsto μ l (𝓝 ν)) (hμ : ∀ᶠ i in l, μ i ∈ momentBall g B) :
    ν ∈ momentBall g B :=
  (isClosed_momentBall hg h _).mem_of_tendsto hw hμ

theorem Mild.tendsto (hf : Mild g f) (hg : Continuous g) (h : 0 ≤ g)
    (hw : Tendsto μ l (𝓝 ν)) (hμ : ∀ᶠ i in l, μ i ∈ momentBall g B) :
    Tendsto (fun i => ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) :=
  (hf.continuousOn hg h _ ν (moment_closed hg h hw hμ)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw, hμ⟩)

theorem moment_closed_lim (hg : Continuous g) (h : 0 ≤ g)
    (hw : Tendsto μ l (𝓝 ν)) (hi : ∀ᶠ i in l, Integrable g (μ i))
    (hb : Tendsto (fun i => ∫ x, g x ∂(μ i)) l (𝓝 B)) :
    ν ∈ momentBall g B := by
  have aux {a} (ha : B < a) : ν ∈ momentBall g a :=
    moment_closed hg h hw ((hi.and (hb.eventually (gt_mem_nhds ha))).mono
      fun _ k => ⟨k.1, k.2.le⟩)
  exact ⟨(aux (lt_add_one B)).1, le_of_forall_gt_imp_ge_of_dense (fun _ ha => (aux ha).2)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
