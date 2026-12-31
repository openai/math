module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Square-root estimate by integrating second differences

For the profit perturbation bound (Paper 1, §23).
-/

namespace OAI.Analysis.Langlands.PerturbEstimate
open MeasureTheory intervalIntegral

variable {R a b : ℝ} {f g : ℝ → ℝ}

private theorem II_shift
    (hf : ∀ a b, IntervalIntegrable f volume a b) (c : ℝ) :
    IntervalIntegrable (fun x => f (x+c)) volume a b := by
  simpa only [add_sub_cancel_right] using (hf (a+c) (b+c)).comp_add_right c

private theorem upper
    (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x y, x ≤ y → f x - f y ≤ R * (y-x)) {ε c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, g t - f t ≤ ε + (f (t-c) + f (t+c) - 2 * f t))
    (hab : a ≤ b) :
    (∫ t in a..b, g t) - (∫ t in a..b, f t) ≤ (b-a)*ε + R*c^2 := by
  let d t := f (t-c) - f t
  have di (x y : ℝ) : IntervalIntegrable d volume x y :=
    (II_shift (fun _ _ => hf.intervalIntegrable) (-c)).sub hf.intervalIntegrable
  have dc := II_shift (a := a) (b := b) di c
  have s : (∫ t in a..b, g t - f t) ≤ ∫ t in a..b, ε + (d t - d (t+c)) := by
    refine integral_mono_on hab (hg.intervalIntegrable.sub hf.intervalIntegrable)
      (intervalIntegrable_const.add ((di a b).sub dc)) ?_
    intro t _
    dsimp [d]
    rw [add_sub_cancel_right]
    linarith only [h t]
  have di' : IntervalIntegrable (fun t => d t - d (t+c)) volume a b :=
    (di a b).sub dc
  rw [intervalIntegral.integral_sub hg.intervalIntegrable hf.intervalIntegrable,
    intervalIntegral.integral_add intervalIntegrable_const di',
    intervalIntegral.integral_sub (di a b) dc,
    integral_comp_add_right, intervalIntegral.integral_const, smul_eq_mul] at s
  refine s.trans (add_le_add le_rfl ?_)
  have e : (∫ t in a..(a+c), d t) ≤ (∫ _ : ℝ in a..(a+c), R*c) := by
    refine integral_mono_on (le_add_of_nonneg_right hc) (di ..)
      intervalIntegrable_const ?_
    intro t _
    simpa only [d, sub_sub_cancel] using hf' (t-c) t (sub_le_self _ hc)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at e
  have j : 0 ≤ ∫ t in b..(b+c), d t :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hc) fun _ _ =>
      sub_nonneg.mpr (hf (sub_le_self _ hc))
  linarith only [e, j, integral_add_adjacent_intervals (di a b) (di b (b+c)),
    integral_add_adjacent_intervals (di a (a+c)) (di (a+c) (b+c))]

private theorem lower
    (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x y, x ≤ y → f x - f y ≤ R * (y-x))
    (hg' : ∀ x y, x ≤ y → g x - g y ≤ R * (y-x))
    (t r : ℝ) (hr : 0 ≤ r) :
    r * (2 * (g t - f t) - R*r) ≤
      (∫ x in (t-r)..(t+r), g x) - ∫ x in (t-r)..(t+r), f x := by
  let d x := g x - f x
  have di (x y : ℝ) : IntervalIntegrable d volume x y :=
    hg.intervalIntegrable.sub hf.intervalIntegrable
  have s : (∫ _ : ℝ in (t-r)..t, 2 * (g t - f t) - R*r)
      ≤ ∫ x in (t-r)..t, d x + d (x+r) := by
    refine integral_mono_on (sub_le_self _ hr) intervalIntegrable_const
      ((di ..).add (II_shift di r)) ?_
    rintro x ⟨h₁,h₂⟩
    have h₃ : t ≤ x+r := sub_le_iff_le_add.mp h₁
    dsimp [d]
    linarith only [hf' _ _ h₂, hg' _ _ h₃, hg h₂, hf h₃]
  rw [intervalIntegral.integral_add (di ..) (II_shift di r),
    integral_comp_add_right, sub_add_cancel,
    integral_add_adjacent_intervals (di ..) (di ..),
    intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at s
  rwa [← intervalIntegral.integral_sub hg.intervalIntegrable hf.intervalIntegrable]

open Filter Topology

public section

/-- Integrated bound for the total perturbation. -/
def Bound (f g : ℝ → ℝ) (R E S : ℝ) : Prop :=
  ∀ {a b : ℝ}, a ≤ b →
    (∫ t in a..b, g t) - (∫ t in a..b, f t) ≤ (b-a)*E + R*S

variable {E S E' S' : ℝ} {k : ℝ → ℝ}

theorem Bound.single
    (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x y, x ≤ y → f x - f y ≤ R * (y-x)) {ε c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, g t - f t ≤ ε + (f (t-c) + f (t+c) - 2 * f t)) :
    Bound f g R ε (c ^ 2) :=
  fun hab => upper hf hg hf' hc h hab

theorem Bound.refl : Bound f f R 0 0 := fun _ => by simp

theorem Bound.mono (h : Bound f g R E S) (hR : 0 ≤ R)
    (he : E ≤ E') (hs : S ≤ S') : Bound f g R E' S' :=
  fun hab => (h hab).trans (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab))
    (mul_le_mul_of_nonneg_left hs hR))

theorem Bound.trans (h : Bound f g R E S) (h' : Bound g k R E' S') :
    Bound f k R (E+E') (S+S') :=
  fun hab => by linarith only [h hab, h' hab]

/-- Perturbation estimate by integrating the second difference. -/
theorem Bound.estimate (h : Bound f g R E S)
    (hR : 0 ≤ R)
    (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x y, x ≤ y → f x - f y ≤ R * (y-x))
    (hg' : ∀ x y, x ≤ y → g x - g y ≤ R * (y-x)) (t : ℝ) :
    g t - f t ≤ E + R * √S := by
  apply ge_of_tendsto (x := 𝓝[>] (√S)) (f := fun r => E + R * r)
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 := lt_of_le_of_lt (Real.sqrt_nonneg S) (show √S < r from hr)
  have hab : t-r ≤ t+r := (sub_le_self _ hr0.le).trans (le_add_of_nonneg_right hr0.le)
  have j := (lower hf hg hf' hg' t r hr0.le).trans (h hab)
  have k : S ≤ r ^ 2 :=
    (Real.sqrt_le_iff.mp (show √S < r from hr).le).2
  apply le_of_mul_le_mul_left _ hr0
  linarith only [j, mul_le_mul_of_nonneg_left k hR]

end
end OAI.Analysis.Langlands.PerturbEstimate
