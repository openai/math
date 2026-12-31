module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Timber

/-!
# Smoothing error
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open MeasureTheory Set Filter Real
open scoped Topology

variable {a b x : ℝ}

lemma latch_mono {r s : Rise} (h : r.val ≤ s.val) :
    latch r a b x ≤ latch s a b x := by
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  by_cases e : exp (-x) ∈ Ioo a b
  · exact max_le_max (min_le_min le_rfl (min_le_min
      (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr e.1.le))
      (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr e.2.le)))) le_rfl
  · rw [tent_of_out _ e,tent_of_out _ e]

lemma latch_mean (k : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (hg₁ : ∀ x, g x ∈ Icc 0 1)
    (ha : 0 < a) (hb : 0 < b)
    {r : ℕ → Rise} (hr : Tendsto (fun n => (r n).val) atTop atTop) :
    Tendsto (fun n => ∫ u in Ioc (-log b) (-log a), (latch (r n) a b u - g u)^k)
      atTop (𝓝 (∫ u in Ioc (-log b) (-log a), (1 - g u)^k)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun s => by fun_prop)
    (integrable_const 1) (fun n => Eventually.of_forall fun u => ?_) ?_
  · rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    exact (abs_sub_le_iff.mpr
      ⟨sub_le_self _ (hg₁ u).1 |>.trans (latch_le ..),
      (sub_le_self _ (latch_nonneg ..)).trans (hg₁ u).2⟩)

  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨s,hs⟩ := (latch_full ha hb hu).exists
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (rise s).val)] with n hn
  rw [le_antisymm (latch_le ..) (hs ▸ latch_mono hn)]

def deficit (r : Rise) (a b : ℝ) :=
  ∫ u in Ioc (-log b) (-log a), (1 - latch r a b u)^2

lemma deficit_tendsto (ha : 0 < a) (hb : 0 < b)
    {r : ℕ → Rise} (hr : Tendsto (fun n => (r n).val) atTop atTop) :
    Tendsto (fun n => deficit (r n) a b) atTop (𝓝 0) := by
  have t := latch_mean 2 (fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩) ha hb hr
  simpa [deficit, show ∀ x : ℝ, (x-1)^2=(1-x)^2 by intro; ring] using t

def latchIntegral (r : Rise) (a b : ℝ) (f : ℝ → ℝ) := ∫ u in Ioc (-log b) (-log a), f (latch r a b u)

lemma latchIntegral_dilate (f) (r) (ha : 0 < a) (hab : a ≤ b) {c} (hc : 0 < c) :
    latchIntegral r (c*a) (c*b) f = latchIntegral r a b f := by
  have h (t) (ht : 0<t) : -log (c*t) = -log t - log c := by
    rw [log_mul hc.ne' ht.ne']
    ring
  have k := neg_le_neg (log_le_log ha hab)
  unfold latchIntegral
  rw [h _ ha, h _ (ha.trans_le hab),
    ← intervalIntegral.integral_of_le k,
    ← intervalIntegral.integral_of_le (sub_le_sub k le_rfl),
    ← intervalIntegral.integral_comp_sub_right]
  congr 1
  funext u
  rw [latch,latch, show -(u - log c) = log c + -u by ring,
    exp_sub, exp_add, exp_log hc, tent_dilate _ _ _ _ hc.le]
  congr 1
  field_simp

namespace Timber

def soften (t : Timber) (r : Rise) : Timber := {t with crest := .tent r}

lemma soften_limit (t : Timber) (ht : t.crest = .sharp) (r) (m h : ℝ) :
    Tendsto (fun s => Line.energy t.lo t.hi (t.profile m h s) ((t.soften r).profile m h s))
      atTop (𝓝 (h^2 * deficit r t.a t.b)) := by
  have hb := t.pos.trans t.lt
  refine ((latch_mean 2 (latch r t.a t.b) (continuous_latch ..) (fun _ =>
    ⟨latch_nonneg .., latch_le ..⟩) t.pos hb (r := rise) steep_top).const_mul _).congr fun s => ?_

  rw [← integral_const_mul, Line.energy]
  simp only [profile, L, soften, ht, Crest.σ]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc t.low le_rfl)]
  · exact integral_congr_ae (.of_forall fun _ => by ring)
  · intro u hu
    have z (σ) := latch_eq_zero σ t.pos hb (fun k => hu.2 (Ioo_subset_Ioc_self k))
    rw [z,z]
    ring

end Timber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
