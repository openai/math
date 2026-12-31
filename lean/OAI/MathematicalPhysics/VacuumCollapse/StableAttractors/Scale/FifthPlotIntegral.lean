module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration of plots

Plot criteria for integration against a fixed measure (pointwise analyticity;
transfer via `plot_of_control`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
public section
noncomputable section

open MeasureTheory

variable {K : Scale} {m : PlotKind} {a b : ℝ}
  {X : Type*} [MeasurableSpace X] {μ : ℋ (Measure X)} {w : ℋ (X → ℝ)}
  {E : ℋ (Type*)} [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]

theorem bd_integral_density {f : ℋ (X → E)}
    (hw : Ev (∀ x, 0 < w x)) (hwi : Ev (Integrable w μ))
    (hm : K.Bd a (∫ x, w x ∂μ))
    (hf : ∀ x : ℋ X, K.Bd b ((w x)⁻¹ • f x)) :
    K.Bd (a + b) (∫ x, f x ∂μ) := by
  intro c hc
  obtain ⟨d, hb, hd⟩ := exists_between (show b < c - a by linarith)
  have hf' : Ev (∀ x, ‖(w x)⁻¹ • f x‖ ≤ K.val ^ d) :=
    Ev.forall_iff.mpr fun x => hf x d hb
  evt [hw, hwi, hf', hm (c - d) (by linarith)] with hw hwi hf hm
  calc
    _ ≤ ∫ x, w x * K.val ^ d ∂μ :=
      norm_integral_le_of_norm_le (hwi.mul_const _) (by
        filter_upwards with x
        specialize hf x
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hw x)).le,
          inv_mul_le_iff₀ (hw x)] at hf
        exact hf)
    _ ≤ K.val ^ (c - d) * K.val ^ d := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm)
        (Real.rpow_nonneg K.pos.le _)
    _ = _ := by rw [← Real.rpow_add K.pos, sub_add_cancel]

variable {f : ℋ (ℝ → X → E)}

theorem pcoeff_integral
    (hi : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (Integrable (f t) μ)) (j : ℋ ℤ) :
    Ev (K.pcoeff m (fun t => ∫ x, f t x ∂μ) j = ∫ x, K.pcoeff m (fun t => f t x) j ∂μ) := by
  have h : Ev (∀ t ∈ K.plotNodes, Integrable (f t) μ) := plotNodes_all hi
  evt [h]
  simp only [pcoeff]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun t ht => (h t ht).smul _

/-- Plot closure under integration against a possibly infinite measure,
assuming pointwise plot control scaled by an integrable density. -/
theorem plot_integral_density
    (hw : Ev (∀ x, 0 < w x)) (hwi : Ev (Integrable w μ))
    (hm : K.Modt (∫ x, w x ∂μ))
    (hi : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (Integrable (f t) μ))
    (hp : ∀ x : ℋ X, K.Plot m (fun t => (w x)⁻¹ • f t x)) :
    K.Plot m (fun t => ∫ x, f t x ∂μ) := by
  obtain ⟨a, ha⟩ := hm
  apply PowerBall.Plot.normed
  apply PowerBall.plot_of_control (Sat.const True)
    (fun x t => (w x)⁻¹ • f t x) (fun x _ => hp x)
  intro b
  refine ⟨b - a, fun n t r ht _ h => ?_⟩
  have hb := bd_integral_density (f := fun x => ∑ i, r i • f (t i) x) (b := b - a)
    hw hwi ha (by
      intro x
      apply (h x trivial).congr
      evt []
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
  apply (hb.mono (by linarith only)).congr
  have hh : Ev (∀ i, Integrable (f (t i)) μ) := by
    rw [Ev, Filter.eventually_all]
    exact fun i => hi _ (ht i)
  evt [hh]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun i _ => (hh i).smul _

theorem plot_integral
    (hμ : Ev (μ Set.univ < ⊤)) (hm : K.Modt (μ.real Set.univ))
    (hi : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (Integrable (f t) μ))
    (hp : ∀ x : ℋ X, K.Plot m (fun t => f t x)) :
    K.Plot m (fun t => ∫ x, f t x ∂μ) := by
  refine plot_integral_density (w := fun _ => 1) (by evt []; simp) ?_ ?_ hi ?_
  · evt [hμ]
    let : IsFiniteMeasure μ := ⟨hμ⟩
    exact integrable_const _
  · simpa using hm
  · simpa

theorem plot_setIntegral {s : ℋ (Set X)}
    (hs : Ev (MeasurableSet s)) (hμ : Ev (μ s < ⊤)) (hm : K.Modt (μ.real s))
    (hi : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (IntegrableOn (f t) s μ))
    (hp : ∀ x : ℋ X, Ev (x ∈ s) → K.Plot m (fun t => f t x)) :
    K.Plot m (fun t => ∫ x in s, f t x ∂μ) := by
  have h : K.Plot m (fun t => ∫ x in s, s.indicator (f t) x ∂μ) := by
    apply plot_integral (by simpa) (by simpa [Measure.real])
    · intro t ht
      evt [hs, hi t ht] with hs hi
      exact Integrable.indicator hi hs
    · intro x
      by_cases hx : Ev (x ∈ s)
      · apply (hp x hx).congr
        intros
        evt [hx]; simp [hx]
      · apply Plot.zero.congr
        intros
        evt [Ev.not_iff.mpr hx] with hn
        simp [hn]
  apply h.congr
  intros
  evt [hs]
  exact setIntegral_congr_fun hs (fun _ hx => Set.indicator_of_mem hx _)

theorem plot_intervalIntegral {f : ℋ (ℝ → ℝ → E)} {x y : ℋ ℝ} (hm : K.Modt (y - x))
    (hi : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (IntervalIntegrable (f t) volume x y))
    (hp : ∀ z : ℋ ℝ, Ev (z ∈ Set.uIoc x y) → K.Plot m (fun t => f t z)) :
    K.Plot m (fun t => ∫ z in x..y, f t z) := by
  have h : K.Plot m (fun t => ∫ z in Set.uIoc x y, f t z) := by
    refine plot_setIntegral (Ev.all measurableSet_Ioc) (Ev.all measure_Ioc_lt_top) ?_
      (by simpa [intervalIntegrable_iff] using hi) hp
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, by simpa [Measure.real, Real.volume_uIoc] using ha.norm⟩
  rcases Ev.or_iff.mp (Ev.all (le_total x y)) with e | e
  · apply h.congr
    intros
    evt [e]
    rw [Set.uIoc_of_le e, intervalIntegral.integral_of_le e]
  · apply h.neg.congr
    intros
    evt [e]
    rw [Set.uIoc_of_ge e, intervalIntegral.integral_of_ge e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
