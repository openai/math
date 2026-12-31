module

public import OAI.NumberTheory.Langlands.EulerData.StripSpectrum
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniqueness / well-definedness for the regularization laws

* Uniqueness of each determinant entire function.
* The eta law's `MeromorphicOn`, as usual, concerns continuation in terms
  of meromorphic germs (ignore isolated value assignments). We verify
  that eta is nevertheless holomorphic pointwise on the convergence
  half-plane; that any two such continuations agree punctured; and that
  residue and finite part are unique.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EulerData

open Complex Set Filter
open scoped Real Topology

variable {ι : Type} {m : ι → ℕ} {lam : ι → ℂ}

private theorem opened (a : ℝ) : IsOpen {z : ℂ | a < z.re} :=
  isOpen_lt continuous_const continuous_re

private theorem atTwo : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re := (opened _).mem_nhds (by simp)

private theorem uniq_entire {f g : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (hg : ∀ z, AnalyticAt ℂ g z) (e : ∀ z : ℂ, 1 < z.re → f z = g z) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hf z) (fun z _ ↦ hg z)
    (atTwo.mono fun z hz ↦ e z hz)

theorem IsDeterminant.unique {f g : MerUnits} (hf : IsDeterminant m lam f)
    (hg : IsDeterminant m lam g) : f = g := by
  have : (f : ℂ → ℂ) = g := uniq_entire hf.entire hg.entire fun s hs ↦ by
    obtain ⟨u, u1, u2, u3⟩ := hf.regularized s hs
    obtain ⟨v, v1, v2, v3⟩ := hg.regularized s hs
    have : u = v := uniq_entire u1.analyticAt v1.analyticAt fun z hz ↦ by
      have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
      exact div_left_inj' hn |>.mp ((u2 z hz).unique (v2 z hz))
    rw [u3, v3, this]
  exact MerUnits.ext (congrFun this)

namespace EtaSeries

noncomputable def term (m : ι → ℕ) (ord : ι → ℝ) (i : ι) (u : ℂ) : ℂ :=
  (m i : ℂ) * Real.sign (ord i) * (((|ord i| : ℝ) : ℂ) / (2 * π)) ^ (-u)

/-- The half-plane identity from `EtaLaw`. -/
def Agrees (m : ι → ℕ) (ord : ι → ℝ) (eta : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, 1 < u.re → HasSum (fun i ↦ term m ord i u) (eta u)

variable {ord : ι → ℝ} {eta eta' : ℂ → ℂ}

private theorem diff (i : ι) {z : ℂ} (hz : 1 < z.re) : DifferentiableAt ℂ (term m ord i) z := by
  unfold term
  exact ((differentiableAt_id.neg).const_cpow (.inr (by
    simpa using (show z ≠ 0 by rintro rfl; norm_num at hz)))).const_mul _

private theorem bound (i : ι) (z : ℂ) {a b : ℝ} (ha : a < z.re) (hb : z.re < b) :
    ‖term m ord i z‖ ≤ ‖term m ord i a‖ + ‖term m ord i b‖ := by
  by_cases h : ord i = 0
  · simp [term, h]
  let x : ℝ := |ord i| / (2 * π)
  have xp : 0 < x := by unfold x; positivity
  have e (w : ℂ) : ‖term m ord i w‖ = ‖(m i : ℂ) * Real.sign (ord i)‖ * x ^ (-w.re) := by
    unfold term
    rw [show (((|ord i| : ℝ) : ℂ) / (2 * π)) = x by simp [x],
      norm_mul, norm_cpow_eq_rpow_re_of_pos xp, neg_re]
  rw [e, e, e, ofReal_re, ofReal_re, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total x 1 with hx|hx
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge xp hx (by linarith))
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)

theorem Agrees.analytic (h : Agrees m ord eta) :
    AnalyticOnNhd ℂ eta {z | 1 < z.re} := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := exists_between (show 1 < z.re from hz)
  obtain ⟨b, hb⟩ := exists_gt z.re
  let U := {w : ℂ | a < w.re ∧ w.re < b}
  have hu : IsOpen U := (opened a).inter (isOpen_lt continuous_re continuous_const)
  have hsum (r : ℝ) (hr : 1 < r) := (h r (by simpa)).summable.norm
  refine DifferentiableOn.analyticAt ?_ (hu.mem_nhds ⟨haz, hb⟩)
  refine (differentiableOn_tsum_of_summable_norm
    ((hsum a ha).add (hsum b (ha.trans (haz.trans hb)))) (F := term m ord)
    (fun i _ hw ↦ (diff i (ha.trans hw.1)).differentiableWithinAt)
    hu (fun i w hw ↦ bound i w hw.1 hw.2)).congr ?_
  exact fun w hw ↦ (h w (ha.trans hw.1)).tsum_eq.symm

theorem Agrees.unique {U : Set ℂ} (hu : IsPreconnected U) (hu2 : 2 ∈ U)
    (h : Agrees m ord eta) (h' : Agrees m ord eta')
    (hm : MeromorphicOn eta U) (hm' : MeromorphicOn eta' U)
    (z : ℂ) (hz : z ∈ U) : eta =ᶠ[𝓝[≠] z] eta' := by
  have h2 : meromorphicOrderAt (eta - eta') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <|
    atTwo.filter_mono nhdsWithin_le_nhds |>.mono fun w hw ↦
      sub_eq_zero.mpr ((h w hw).unique (h' w hw))
  have h0 : meromorphicOrderAt (eta - eta') z = ⊤ :=
    by_contra fun hn ↦
      (hm.sub hm').meromorphicOrderAt_ne_top_of_isPreconnected hu hz hu2 hn h2
  exact (meromorphicOrderAt_eq_top_iff.mp h0).mono fun _ ↦ sub_eq_zero.mp

private theorem polar_limit {g : ℂ → ℂ} (hc : ContinuousAt g 0) (r : ℂ) :
    Tendsto (fun z ↦ z * (r / z + g z)) (𝓝[≠] 0) (𝓝 r) := by
  have : ContinuousAt (fun z ↦ r + z * g z) 0 := by fun_prop
  have H : Tendsto (fun z ↦ r + z * g z) (𝓝[≠] 0) (𝓝 r) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using this.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mul_add, mul_div_cancel₀ _ (show z ≠ 0 from hz)]

theorem polar_unique {r r' : ℂ} {g g' : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg' : AnalyticAt ℂ g' 0)
    (e : ∀ᶠ z in 𝓝[≠] (0 : ℂ), r / z + g z = r' / z + g' z) :
    r = r' ∧ g 0 = g' 0 := by
  obtain rfl : r = r' :=
    tendsto_nhds_unique_of_eventuallyEq (polar_limit hg.continuousAt r)
      (polar_limit hg'.continuousAt r') (e.mono fun _ h ↦ congrArg _ h)
  exact ⟨rfl, tendsto_nhds_unique_of_eventuallyEq hg.continuousAt.continuousWithinAt
    hg'.continuousAt.continuousWithinAt (e.mono fun _ h ↦ add_left_cancel h)⟩

end EtaSeries

/-- Unit-interval bound suffices for `HasStripSpectrum.count`. -/
theorem count_of_unit_interval (m : ℂ → ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ T : ℝ, ∀ s : Finset ℂ, (∀ z ∈ s, T ≤ z.im ∧ z.im ≤ T + 1) →
      (∑ z ∈ s, (m z : ℝ)) ≤ C * Real.log (2 + |T|)) :
    MerUnits.GoodCount (fun z ↦ (m z : ℤ)) := by
  apply count_of_window (C := 3 * C)
  intro T s hs
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z ↦ T ≤ z.im)]
  have H z hz := abs_le.mp (hs z hz)
  refine (add_le_add (h T _ ?_) (h (T - 1) _ ?_)).trans ?_
  · intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    constructor <;> linarith [H z hz]
  · intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    constructor <;> linarith [H z hz]
  · have h1 := abs_sub (a := T) (b := (1:ℝ))
    rw [abs_one] at h1
    have h2 := Real.log_le_log (show 0 < 2 + |T - 1| by positivity)
      (show 2 + |T - 1| ≤ (2 + |T|)^2 by nlinarith [abs_nonneg T])
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [mul_le_mul_of_nonneg_left h2 hc]

end OAI.NumberTheory.Langlands.EulerData
