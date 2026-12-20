module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Comparing an array to an integral

If all array entries from the mesh index of t onward eventually have
upper bound f(t)+ε, a limit of lower bounds on array sums times mesh
is bounded by the integral of f.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Filter MeasureTheory Set Topology

private lemma integral_mesh (x : ℕ → ℝ) {v : ℝ} (hv : 0 < v) (a : ℝ) (m : ℕ) :
    let g t := x ⌊(t-a)*v⌋₊
    let I := Ico a (a + m/v)
    IntegrableOn g I ∧ (∫ t in I, g t) = (∑ i ∈ Finset.range m, x i) / v := by
  intro g
  induction m with
  | zero => simp
  | succ m ih =>
    let s := a + m/v
    let t := a + (m+1 : ℕ)/v
    have eq : EqOn g (fun _ ↦ x m) (Ico s t) := by
      rintro u ⟨lo,hi⟩
      refine congrArg x (Nat.floor_eq_on_Ico m _ ⟨?_,?_⟩)
      · rwa [← div_le_iff₀ hv, le_sub_iff_add_le']
      · rw [← lt_div_iff₀ hv, sub_lt_iff_lt_add']; simpa [t] using hi
    have h₁ : a ≤ s := le_add_of_nonneg_right (by positivity)
    have h₂ : s ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by simp) hv.le)
    have h : IntegrableOn g (Ico s t) :=
      (integrableOn_const measure_Ico_lt_top.ne).congr_fun eq.symm measurableSet_Ico
    rw [← Ico_union_Ico_eq_Ico h₁ h₂]
    refine ⟨ih.1.union h,?_⟩
    have hd : Disjoint (Ico a s) (Ico s t) :=
      Set.disjoint_left.mpr fun _ h k ↦ h.2.not_ge k.1
    rw [setIntegral_union hd measurableSet_Ico ih.1 h, ih.2,
      setIntegral_congr_fun measurableSet_Ico eq, setIntegral_const,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h₂), smul_eq_mul,
      Finset.sum_range_succ]
    simp only [s,t, Nat.cast_add, Nat.cast_one]
    ring

theorem le_integral_mesh (x : ℕ → ℕ → ℝ) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (m : ℕ → ℕ) {a b : ℝ} (he : ∀ n, a + m n / v n = b)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ico a b))
    {c : ℕ → ℝ} {C : ℝ} (hc : Tendsto c atTop (𝓝 C))
    (lo : ∀ n, c n ≤ (∑ i ∈ Finset.range (m n), x n i) / v n)
    (hi : ∀ t, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i ≥ ⌊(t-a)*v n⌋₊, x n i ≤ f t + ε) :
    C ≤ ∫ t in Ico a b, f t := by
  let μ := volume.restrict (Ico a b)
  let g n t := x n ⌊(t-a)*v n⌋₊
  have gl (n) : Integrable (g n) μ ∧ c n ≤ ∫ t, g n t ∂μ := by
    have h := integral_mesh (x n) (hv n) a (m n)
    rw [he] at h
    exact ⟨h.1,(lo n).trans_eq h.2.symm⟩
  change Integrable f μ at hf
  let F n t := max (g n t) (f t)
  have hF (n) : Integrable (F n) μ := (gl n).1.sup hf
  have lim : Tendsto (fun n ↦ ∫ t, F n t ∂μ) atTop (𝓝 (∫ t, f t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ max (f a + 1) ‖f t‖)
      (Eventually.of_forall fun n ↦ (hF n).aestronglyMeasurable) ?_
      ((integrable_const _).sup hf.norm) (Eventually.of_forall fun t ↦ ?_)
    · filter_upwards [hi a 1 one_pos] with n h
      refine Eventually.of_forall fun t ↦ ?_
      have u : g n t ≤ f a + 1 := h _ (by simp)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨(neg_le_neg (le_max_right ..)).trans ((neg_abs_le _).trans (le_max_right ..)),
         max_le_max u (le_abs_self _)⟩
    · refine tendsto_order.2
        ⟨fun _ h ↦ Eventually.of_forall fun _ ↦ h.trans_le (le_max_right ..), ?_⟩
      intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_between hy
      filter_upwards [hi t (z - f t) (sub_pos.mpr hz)] with n h
      exact max_lt (((h _ le_rfl).trans_eq (add_sub_cancel ..)).trans_lt hzy) hy
  exact le_of_tendsto_of_tendsto' hc lim fun n ↦
    (gl n).2.trans (integral_mono (gl n).1 (hF n) (fun _ ↦ le_max_left ..))

end OAI.NumberTheory.BSD.RADCOM.C11
