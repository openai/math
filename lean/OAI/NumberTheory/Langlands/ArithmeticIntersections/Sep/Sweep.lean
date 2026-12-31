module

public import OAI.NumberTheory.Langlands.BTEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analytic comparison of Busemann values via sweeping thresholds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sweep

open Filter MeasureTheory Set Topology
set_option autoImplicit false

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Relative call at a threshold. -/
def call (o x y : X) (t s : ℝ) :=
  gap x (shift y (-t * s)) - gap o (shift y (-t * s))

theorem continuous_call (o x y : X) (t : ℝ) : Continuous (call o x y t) :=
  ((continuous_gap_shift _ _).sub (continuous_gap_shift _ _)).comp
    (continuous_const.mul continuous_id')

theorem norm_call (o x y : X) (t s : ℝ) : ‖call o x y t s‖ ≤ max (gap o x) (gap x o) := by
  rw [call, Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp ((by rw [neg_sub]; exact sub_le_iff_le_add.mpr (gap_triangle ..) :
    -(gap x (shift y (-t * s)) - gap o (shift y (-t * s))) ≤ gap o x).trans (le_max_left ..)),
    (sub_le_iff_le_add.mpr (gap_triangle ..)).trans (le_max_right ..)⟩

def brackets (x y : X) (r : ℝ) : Prop :=
  shift y (-r) ≤ x ∧ x ≤ shift y r

private theorem energy (x y : X) (H t : ℝ) (hb : brackets x y (t * H)) :
    d₂ x (shift y (-(t*H))) ^ 2 =
      2 * (t * ∫ s in -H..H, gap x (shift y (-t * s))) := by
  rw [d₂_sq, sqGap_of_le hb.1, add_zero, ← sub_zero (sqGap ..),
    ← sqGap_of_le hb.2, sqGap_shift_right, sqGap_shift_right, ← mul_sub,
    intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_gap_shift ..) (integrableOn_gap_shift ..)]
  congr 1
  have e := intervalIntegral.smul_integral_comp_mul_left (a := -H) (b := H)
    (fun s => gap x (shift y s)) (-t)
  rw [neg_mul_neg, smul_eq_mul, neg_mul t H, neg_mul, intervalIntegral.integral_symm (-(t * H))] at e
  exact (neg_inj.mp e).symm

variable [MetricSpace X] [BTMetric X]

/-- Sweeping identity, at times when the thresholds cover both points. -/
theorem identity (o x y : X) {H t : ℝ} (hH : 0 ≤ H) (ht : 0 < t)
    (bo : brackets o y (t*H)) (bx : brackets x y (t*H)) :
    (dist x y ^ 2 - dist o y ^ 2) / (2*t) =
      (∫ s in Ioc (-H) H, call o x y t s) - H * (rk x - rk o) := by
  rw [dist_eq_d₂, dist_eq_d₂, div_eq_iff (by positivity : 2*t ≠ 0),
    ← intervalIntegral.integral_of_le (neg_le_self hH)]
  have c (z : X) : Continuous (fun s => gap z (shift y (-t * s))) :=
    (continuous_gap_shift _ _).comp (continuous_const.mul continuous_id')
  unfold call
  rw [intervalIntegral.integral_sub ((c x).intervalIntegrable ..) ((c o).intervalIntegrable ..)]
  have hx := energy x y H t bx
  have ho := energy o y H t bo
  rw [d₂_shift_right_sq] at hx ho
  linarith only [hx, ho]

variable {H : ℝ} {o x : X} {y : ℝ → X}

/-- Eventual coverage. -/
def Wide (H : ℝ) (o x : X) (y : ℝ → X) : Prop :=
  ∀ᶠ t in atTop, brackets o (y t) (t*H) ∧ brackets x (y t) (t*H)

theorem limit (hH : 0 ≤ H) (b : Wide H o x y)
    {f : ℝ → ℝ} (hf : ∀ᵐ s, Tendsto (fun t => call o x (y t) t s) atTop (𝓝 (f s))) :
    IntegrableOn f (Ioc (-H) H) ∧
      limUnder atTop (fun t => (dist x (y t) ^ 2 - dist o (y t) ^ 2) / (2*t)) =
        (∫ s in Ioc (-H) H, f s) - H * (rk x - rk o) := by
  let m := volume.restrict (Ioc (-H) H)
  let a := max (gap o x) (gap x o)
  have c (t) : AEStronglyMeasurable (call o x (y t) t) m :=
    (continuous_call ..).aestronglyMeasurable
  have hlim : ∀ᵐ s ∂m, Tendsto (fun t => call o x (y t) t s) atTop (𝓝 (f s)) :=
    ae_restrict_of_ae hf
  constructor
  · apply (integrable_const a (μ := m)).mono'
      (aestronglyMeasurable_of_tendsto_ae _ c hlim)
    exact hlim.mono fun s h => le_of_tendsto' h.norm (fun _ => norm_call ..)
  apply Tendsto.limUnder_eq
  refine ((tendsto_integral_filter_of_dominated_convergence (fun _ => a) (.of_forall c)
    (.of_forall fun _ => .of_forall fun _ => norm_call ..) (integrable_const _) hlim).sub_const
      (H * (rk x - rk o))).congr' ?_
  filter_upwards [b, eventually_gt_atTop 0] with t bt ht using
    (identity _ _ _ hH ht bt.1 bt.2).symm

omit [MetricSpace X] [BTMetric X] in
lemma wide_of_growth (bx : IsScalarBound o x)
    (by' : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → brackets (y t) o (t*C)) :
    ∀ᶠ K in atTop, Wide K o x y := by
  obtain ⟨B, blo, bhi⟩ := bx
  obtain ⟨C, yc⟩ := by'
  filter_upwards [eventually_ge_atTop (C+1)] with K hk
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 0] with t tb t0
  have d : t ≤ t*K - t*C := by linarith [mul_le_mul_of_nonneg_left hk t0]
  obtain ⟨ylo,yhi⟩ := yc t t0
  have h₁ := shift_mono yhi (le_refl (-(t*K)))
  have h₂ := shift_mono ylo (le_refl (t*K))
  rw [shift_shift] at h₁ h₂
  exact ⟨⟨h₁.trans (shift_le _ (by linarith)), (le_shift _ (by linarith)).trans h₂⟩,
    h₁.trans ((shift_mono le_rfl (by linarith)).trans blo),
    bhi.trans ((shift_mono le_rfl (by linarith)).trans h₂)⟩

/-- Busemann value at x based at o (convex sign, times speed). -/
def B (o x : X) (y : ℝ → X) :=
  limUnder atTop (fun t => (dist x (y t) ^ 2 - dist o (y t) ^ 2) / (2*t))

variable {X' : Type*} [Lattice X'] [Ranked X'] [BT X'] [MetricSpace X'] [BTMetric X']
  {o' x' : X'} {y' : ℝ → X'}

/-- Comparison principle. Take the fee as the prefix projection cost at
a speed threshold s. Call stabilization and comparison will come from a
wide block gap, for all s away from finitely many speeds. -/
theorem compare
    (b : ∀ᶠ K in atTop, Wide K o x y) (b' : ∀ᶠ K in atTop, Wide K o' x' y')
    (eq : rk x - rk o = rk x' - rk o')
    {fee : ℝ → ℝ} (hf : Integrable fee) (hn : ∀ s, 0 ≤ fee s)
    (hc : ∀ᵐ s, ∃ a a', a' ≤ a + fee s ∧
      ∀ᶠ t in atTop, call o x (y t) t s = a ∧ call o' x' (y' t) t s = a') :
    B o' x' y' ≤ B o x y + ∫ s, fee s := by
  let f (s) := limUnder atTop fun t => call o x (y t) t s
  let f' (s) := limUnder atTop fun t => call o' x' (y' t) t s
  have hlim : ∀ᵐ s, Tendsto (fun t => call o x (y t) t s) atTop (𝓝 (f s)) ∧
      Tendsto (fun t => call o' x' (y' t) t s) atTop (𝓝 (f' s)) ∧ f' s ≤ f s + fee s := by
    filter_upwards [hc] with s hs
    obtain ⟨a,a',h,e⟩ := hs
    have h₁ := (tendsto_const_nhds (x := a)).congr' (e.mono fun _ h => h.1.symm)
    have h₂ := (tendsto_const_nhds (x := a')).congr' (e.mono fun _ h => h.2.symm)
    rw [show f s = _ from h₁.limUnder_eq, show f' s = _ from h₂.limUnder_eq]
    exact ⟨h₁,h₂,h⟩
  obtain ⟨K,k,b,b'⟩ := ((eventually_ge_atTop 0).and (b.and b')).exists
  obtain ⟨i,e⟩ := limit k b (hlim.mono fun _ h => h.1)
  obtain ⟨i',e'⟩ := limit k b' (hlim.mono fun _ h => h.2.1)
  unfold B
  rw [e,e',eq, sub_add_eq_add_sub, sub_le_sub_iff_right]
  calc
    _ ≤ ∫ s in Ioc (-K) K, f s + fee s :=
      integral_mono_ae i' (i.add hf.integrableOn)
        (ae_restrict_of_ae (hlim.mono fun _ h => h.2.2))
    _ ≤ _ := by
      rw [integral_add i hf.integrableOn]
      exact add_le_add le_rfl (setIntegral_le_integral hf (.of_forall hn))

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
