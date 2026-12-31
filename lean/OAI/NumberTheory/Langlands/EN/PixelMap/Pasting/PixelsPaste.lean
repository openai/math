module

public import OAI.NumberTheory.Langlands.EN.Pixels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.EntropySplit

/-! # Consequences of measurable pasting -/

public section

namespace OAI.NumberTheory.Langlands.EN.PixelMap

open Lab _root_.Filter Topology MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K} {A B : Lab K}
  {P : PixelMap G μ H}

theorem Pasting.thick (hp : P.Pasting) : P.Thick := by
  intro A x
  let f ω := dist (P.image x ω) (P.image 0 ω) ^ 2
  have hi : Integrable f μ := P.integrable_dist_sq _ _
  obtain ⟨g,hg,hf⟩ := hi.aestronglyMeasurable.aemeasurable
  let s (n : ℕ) := {ω | g ω ≤ (n:ℝ)}
  have hs (n) : MeasurableSet (s n) := measurableSet_le hg measurable_const
  choose y hy using fun n => hp (hs n) x 0
  have hr (n : ℕ) : P.Reg (y n) := by
    refine ⟨Real.sqrt n, ?_⟩
    filter_upwards [hf, hy n] with ω hf hy
    by_cases h : ω ∈ s n
    · rw [hy.1 h, ← P.image_zero A ω]
      exact Real.le_sqrt_of_sq_le (hf.trans_le h)
    · rw [hy.2 h, image_zero, dist_self]; exact Real.sqrt_nonneg _
  refine mem_closure_of_tendsto ?_ (.of_forall hr : ∀ᶠ n in atTop, P.Reg (y n))
  rw [tendsto_iff_dist_tendsto_zero]
  suffices h : Tendsto (fun n => dist x (y n) ^ 2) atTop (𝓝 0) by
    simpa [dist_comm x] using h.sqrt
  simp_rw [← P.integral_dist_sq]
  rw [← integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence f
    (fun n => (P.integrable_dist_sq _ _).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [hy n] with ω hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h : ω ∈ s n
    · simp [hy.1 h, f]
    · rw [hy.2 h]
  · filter_upwards [ae_all_iff.mpr hy] with ω h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g ω))] with n hn
    simp [(h n).1 hn]

theorem Pasting.nearest (hp : P.Pasting) : P.Nearest := by
  intro A B x a b
  let d (y : State G (A.prod B)) ω := dist (P.image x ω) (P.image y ω) ^ 2
  let f := d (splitProj x)
  let g := d (a ⊗ₑ b)
  obtain ⟨u,hu,h₁⟩ := (P.integrable_dist_sq x (splitProj x)).aestronglyMeasurable.aemeasurable
  obtain ⟨v,hv,h₂⟩ := (P.integrable_dist_sq x (a ⊗ₑ b)).aestronglyMeasurable.aemeasurable
  let s := {ω | u ω ≤ v ω}
  have hs : MeasurableSet s := measurableSet_le hu hv
  obtain ⟨a',ha⟩ := hp hs (split x).1 a
  obtain ⟨b',hb⟩ := hp hs (split x).2 b
  let k := d (a' ⊗ₑ b')
  have hfg : ∀ᵐ ω ∂μ, k ω ≤ f ω ∧ k ω ≤ g ω := by
    filter_upwards [ha, hb, h₁, h₂, P.ae_tens a' b', P.ae_tens a b,
      P.ae_tens (split x).1 (split x).2] with ω ha hb h₁ h₂ e e' e''
    dsimp [f, g, k, d]
    by_cases h : ω ∈ s
    · rw [e, ha.1 h, hb.1 h, ← e'']
      exact ⟨le_rfl, h₁.trans_le (h₂.symm ▸ (show u ω ≤ v ω from h))⟩
    · rw [e, ha.2 h, hb.2 h, ← e', h₁, h₂]
      exact ⟨le_of_not_ge h, le_rfl⟩
  have hi : Integrable (f-k) μ :=
    (P.integrable_dist_sq _ _).sub (P.integrable_dist_sq _ _)
  have hnn : 0 ≤ᵐ[μ] (f-k) :=
    hfg.mono fun ω h => sub_nonneg.mpr h.1
  have he : (f-k) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    unfold f k d
    rw [integral_sub' (P.integrable_dist_sq _ _) (P.integrable_dist_sq _ _),
      P.integral_dist_sq, P.integral_dist_sq, sub_nonpos]
    exact pow_le_pow_left₀ dist_nonneg (splitProj_min x a' b') _
  filter_upwards [he, hfg] with ω he h
  exact le_of_sq_le_sq ((sub_eq_zero.mp he).trans_le h.2) dist_nonneg

end OAI.NumberTheory.Langlands.EN.PixelMap
