module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Dini
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section

open Filter Topology

namespace Dini

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem of_deriv (h : HasDerivAt f a 0) : Dini f a := by
  intro c hc
  filter_upwards [(h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).eventually
    (gt_mem_nhds hc)] with t ht
  simpa [smul_eq_mul, div_eq_inv_mul] using ht.le

theorem const (x : ℝ) : Dini (fun _ => x) 0 := of_deriv (hasDerivAt_const ..)

theorem mono (h : Dini f a) (e : a ≤ b) : Dini f b :=
  fun _ hc => h _ (e.trans_lt hc)

theorem congr (h : Dini f a) (eq : g =ᶠ[𝓝 0] f) : Dini g a := by
  intro c hc
  filter_upwards [h c hc, eq.filter_mono nhdsWithin_le_nhds] with t ht he
  rwa [he, eq.eq_of_nhds]

theorem add (h : Dini f a) (h' : Dini g b) :
    Dini (fun t => f t + g t) (a + b) := by
  intro c hc
  obtain ⟨d, hda, hdc⟩ := exists_between (show a < c - b from by linarith)
  filter_upwards [h d hda, h' (c - d) (by linarith)] with t hf hg
  rw [add_sub_add_comm, add_div]
  linarith

theorem const_mul (h : Dini f a) (hb : 0 ≤ b) :
    Dini (fun t => b * f t) (b * a) := by
  rcases hb.eq_or_lt with hb|hb
  · simp [← hb]
    exact const 0
  intro c hc

  filter_upwards [h (c / b) ((lt_div_iff₀' hb).mpr hc)] with t ht
  rw [← mul_sub, mul_div_assoc]
  exact (le_div_iff₀' hb).mp ht

/-- Product rule with a differentiable factor to the left. -/
theorem mul_left (h : Dini f a) (hf : ContinuousAt f 0)
    (hg : HasDerivAt g b 0) (h0 : 0 ≤ g 0) :
    Dini (fun t => g t * f t) (b * f 0 + g 0 * a) := by
  have he : Tendsto (fun t => (g t - g 0) / t * f t) (𝓝[>] 0) (𝓝 (b * f 0)) := by
    simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using
      (hg.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).mul
        (hf.tendsto.mono_left nhdsWithin_le_nhds)
  have he' : Dini (fun t => (g t - g 0) * f t) (b * f 0) := by
    intro c hc
    filter_upwards [he.eventually (gt_mem_nhds hc)] with t ht
    simpa only [div_mul_eq_mul_div, sub_self, zero_mul, sub_zero] using ht.le
  apply (he'.add (h.const_mul h0)).congr
  filter_upwards with t
  ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Dini (f i) (b i)) :
    Dini (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with

  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mean_value (hf : Continuous f)
    (h : ∀ x, Dini (fun t => f (x + t)) b)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ f 0 + t * b := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun x => f 0 + x * b)
    (B' := fun _ => b) (b := t) hf.continuousOn
    (show f 0 ≤ _ from by simp) (by fun_prop) ?_ ?_ ⟨ht, le_rfl⟩
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    simpa using (((hasDerivAt_id' x).mul_const b).const_add (f 0))
  intro x _ c hc
  have he : Tendsto (fun y => y - x) (𝓝[>] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ?_ (eventually_mem_nhdsWithin.mono fun y (hy : x < y) => sub_pos.mpr hy)
    simpa only [sub_self, id_eq] using
      ((tendsto_id.mono_left (show 𝓝[>] x ≤ 𝓝 x from nhdsWithin_le_nhds)).sub_const x)
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  apply Eventually.frequently
  filter_upwards [he.eventually (h x d hd)] with y hy
  apply lt_of_le_of_lt _ hdc
  simpa [slope_def_module, smul_eq_mul, div_eq_inv_mul] using hy

end Dini

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
