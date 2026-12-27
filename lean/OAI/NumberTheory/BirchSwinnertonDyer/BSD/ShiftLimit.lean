module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Threshold

/-!
## Displacement compatibility with embeddings and limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory BoundedContinuousFunction



section
variable {X Y : Type*} [Lattice X] [Shifted X] [FiniteArea X]
  [Lattice Y] [Shifted Y] [FiniteArea Y] {x y : X} {a b : Y}

theorem disp_covariant {c : ℝ} (hc : 0 < c)
    (h : ∀ t, gap b (shift (c*t) a) = c * gap y (shift t x)) :
    disp a b = (disp x y).map (fun u => c*u) := by
  refine disp_eq_map ((disp_integrable x y).const_mul c) (fun s => ?_)
  obtain ⟨t,rfl⟩ : ∃ t, s = c*t := ⟨s/c,(mul_div_cancel₀ s hc.ne').symm⟩
  rw [h,← disp_call, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    simp [posPart_def, ← mul_sub,mul_max_of_nonneg _ _ hc.le])

theorem disp_eq_of_gap (h : ∀ t, gap b (shift t a) = gap y (shift t x)) :
    disp a b = disp x y := by
  refine disp_eq (disp_integrable ..) fun t => ?_
  rw [h,disp_call]

end

private def test (n t : ℝ) : ℝ →ᵇ ℝ :=
  mkOfBound ⟨rampR n t,continuous_rampR ..⟩ 1 fun x y => by
    obtain ⟨x₁,x₂⟩ := rampR_bounds n t x
    obtain ⟨y₁,y₂⟩ := rampR_bounds n t y
    rw [Real.dist_eq,abs_le]
    dsimp
    constructor <;> linarith

private lemma test_lim (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun n => ∫ x, test n t x ∂μ) atTop (𝓝 (μ.real (Ici t))) := by
  rw [← mul_one (μ.real (Ici t)), ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => (test n t).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    (integrable_const _) (Eventually.of_forall fun x => rampR_tendsto ..)
  obtain ⟨h,k⟩ := rampR_bounds n t x
  change ‖rampR n t x‖ ≤ 1
  rwa [Real.norm_of_nonneg h]

private lemma test_call {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable (fun x => x) μ)
    {n : ℝ} (hn : 0 < n) (t : ℝ) :
    (∫ x, test n t x ∂μ) =
    n*((∫ x, (x-(t-1/n))⁺ ∂μ) - ∫ x, (x-t)⁺ ∂μ) := by
  have ic (a : ℝ) : Integrable (fun x => (x-a)⁺) μ := P2.integrable_call hi a
  rw [← integral_sub (ic _) (ic _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change rampR n t x = n*((x-(t-1/n))⁺ - (x-t)⁺)
  rw [mul_sub,posPart_def,posPart_def,mul_max_of_nonneg _ _ hn.le,mul_max_of_nonneg _ _ hn.le,
    mul_zero,show n*(x-(t-1/n)) = 1+n*(x-t) by
      linarith only [mul_div_cancel₀ (1:ℝ) hn.ne'], rampR]
  grind

theorem law_eq_of_weak_of_call {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
    (hi : ∀ i, Integrable (fun x => x) (μ i)) (hn : Integrable (fun x => x) ν)
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ω)))
    (hc : ∀ t, Tendsto (fun i => ∫ x, (x-t)⁺ ∂μ i) l (𝓝 (∫ x, (x-t)⁺ ∂ν))) :
    ν = ω := by
  refine ν.ext_of_Ici ω fun t => ?_
  have h : ν.real (Ici t) = ω.real (Ici t) := by
    refine tendsto_nhds_unique_of_eventuallyEq (test_lim ν t) (test_lim ω t) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    refine tendsto_nhds_unique ?_ (hw (test n t))
    simp only [test_call hn hn', test_call (hi _) hn']
    exact ((hc _).sub (hc _)).const_mul n
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ω), h]

end BSD.H2

namespace BSD.CAT.UL
open Set _root_.Filter Filter Topology MeasureTheory BoundedContinuousFunction H2

variable {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [∀ i, Shifted (X i)]
  [∀ i, MetricSpace (X i)] [∀ i, Loose (X i)] {l : Ultrafilter ι} [MassConv l X]
  {o x y : ∀ i, X i} {a b : UL l o}

theorem Rep.disp_eq_of_weak (hx : a.Rep x) (hy : b.Rep y)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ t, f t ∂disp (x i) (y i))
      (l : Filter ι) (𝓝 (∫ t, f t ∂ν))) :
    disp a b = ν := by
  refine law_eq_of_weak_of_call (fun _ => disp_integrable ..) (disp_integrable ..) hw (fun t => ?_)
  simp only [disp_call]
  exact hy.gap_lim (hx.shift t)

theorem Rep.disp_eq_of_tendsto (hx : a.Rep x) (hy : b.Rep y)
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto μ (l : Filter ι) (𝓝 ν))
    (hm : ∀ᶠ i in (l : Filter ι), disp (x i) (y i) = μ i) :
    disp a b = ν := by
  refine hx.disp_eq_of_weak hy (fun f =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f).congr' ?_)
  filter_upwards [hm] with i hi using by rw [hi]

theorem Rep.near_of_tendsto (hx : a.Rep x) (hy : b.Rep y)
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hw : Tendsto μ (l : Filter ι) (𝓝 ν))
    (hm : ∀ᶠ i in (l : Filter ι), disp (x i) (y i) = μ i)
    (hs : Tendsto (fun i => dist (x i) (y i) ^ 2)
      (l : Filter ι) (𝓝 (∫ t, t^2 ∂ν))) :
    Near a b := by
  rw [near_iff_disp_sq, hx.disp_eq_of_tendsto hy hw hm]
  exact tendsto_nhds_unique hs ((hx.dist_lim hy).pow 2)

end BSD.CAT.UL

end OAI.NumberTheory.BirchSwinnertonDyer
