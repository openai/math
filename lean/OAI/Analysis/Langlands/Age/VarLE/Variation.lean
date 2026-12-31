module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Variation certificates on the line

We use elementary upper bounds, no need to calculate the actual total variation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace OAI.Analysis.Langlands.Age

/-- Certificate that total variation is at most B: increments dominated by
increments of v with values in [0,B]. -/
def VarLE (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ x, v x ∈ Icc 0 B) ∧ ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x

namespace VarLE

variable {f g : ℝ → ℝ} {A B : ℝ}

theorem nonneg (hf : VarLE f A) : 0 ≤ A := by
  obtain ⟨v, hv, -⟩ := hf
  exact (hv 0).1.trans (hv 0).2

theorem mono (hf : VarLE f A) (h : A ≤ B) : VarLE f B := by
  obtain ⟨v, hv, he⟩ := hf
  exact ⟨v, fun x => ⟨(hv x).1, (hv x).2.trans h⟩, he⟩

theorem const (c : ℝ) : VarLE (fun _ => c) 0 :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem of_monotone (hf : Monotone f) (hb : ∀ x, f x ∈ Icc 0 B) : VarLE f B :=
  ⟨f, hb, fun _ _ h => le_of_eq (abs_of_nonneg (sub_nonneg.mpr (hf h)))⟩

theorem of_antitone (hf : Antitone f) (hb : ∀ x, f x ∈ Icc 0 B) : VarLE f B := by
  refine ⟨fun x => B - f x, fun x => ⟨sub_nonneg.mpr (hb x).2, sub_le_self _ (hb x).1⟩,
    fun x y h => ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (hf h))]
  linarith

theorem transform₂ (hf : VarLE f A) (hg : VarLE g B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℝ → ℝ}
    (hk : ∀ x y, |k y - k x| ≤ a * |f y - f x| + b * |g y - g x|) :
    VarLE k (a * A + b * B) := by
  obtain ⟨v, hv, hv'⟩ := hf
  obtain ⟨w, hw, hw'⟩ := hg
  refine ⟨fun x => a * v x + b * w x, fun x => ?_, fun x y h => (hk x y).trans ?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hv x).1) (mul_nonneg hb (hw x).1),
      add_le_add (mul_le_mul_of_nonneg_left (hv x).2 ha)
        (mul_le_mul_of_nonneg_left (hw x).2 hb)⟩
  · rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv' x y h) ha)
      (mul_le_mul_of_nonneg_left (hw' x y h) hb)

theorem transform (hf : VarLE f A) {a : ℝ} (ha : 0 ≤ a)
    (hk : ∀ x y, |g y - g x| ≤ a * |f y - f x|) : VarLE g (a * A) := by
  simpa using hf.transform₂ (k := g) hf ha (le_refl 0) (by simpa)

theorem add (hf : VarLE f A) (hg : VarLE g B) : VarLE (f + g) (A + B) := by
  rw [← one_mul A, ← one_mul B]
  refine hf.transform₂ hg zero_le_one zero_le_one (fun x y => ?_)
  simp only [Pi.add_apply, add_sub_add_comm (f y), one_mul]
  exact abs_add_le ..

theorem neg (hf : VarLE f A) : VarLE (-f) A := by
  rw [← one_mul A]
  exact hf.transform zero_le_one fun x y => by
    simp only [Pi.neg_apply, neg_sub_neg, one_mul, abs_sub_comm, le_refl]

theorem sub (hf : VarLE f A) (hg : VarLE g B) : VarLE (f - g) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : VarLE f A) (hg : VarLE g B)
    {a b : ℝ} (ha : ∀ x, |f x| ≤ a) (hb : ∀ x, |g x| ≤ b) :
    VarLE (f * g) (b * A + a * B) := by
  refine hf.transform₂ hg ((abs_nonneg _).trans (hb 0)) ((abs_nonneg _).trans (ha 0))
    (fun x y => ?_)
  rw [show (f*g) y - (f*g) x = g y * (f y - f x) + f x * (g y - g x) by
    simp only [Pi.mul_apply]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact hb y
  · exact ha x

theorem indicator_one {I : Set ℝ} (h : I.OrdConnected) :
    VarLE (I.indicator (fun _ => 1)) 2 := by
  classical
  let up (x : ℝ) := ∃ y ∈ I, y ≤ x
  refine ⟨fun x => if up x then if x ∈ I then 1 else 2 else 0,
    fun x => by dsimp only; split_ifs <;> constructor <;> norm_num, fun x y hxy => ?_⟩
  dsimp only
  have mem_up {x} (hx : x ∈ I) : up x := ⟨x, hx, le_rfl⟩
  by_cases hy : y ∈ I
  · rw [ite_eq_left (mem_up hy), ite_eq_left hy, indicator_of_mem hy]
    split
    · next hx =>
        obtain ⟨z, hz, hzx⟩ := hx
        have hx : x ∈ I := h.out hz hy ⟨hzx, hxy⟩
        simp [hx]
    · next hx =>
        rw [indicator_of_notMem (mt mem_up hx)]
        norm_num
  · by_cases hx : up x
    · have huy : up y := by obtain ⟨z, hz, hzx⟩ := hx; exact ⟨z, hz, hzx.trans hxy⟩
      rw [ite_eq_left huy, ite_eq_right hy, ite_eq_left hx]
      by_cases hxx : x ∈ I <;> norm_num [hy, hxx]
    · rw [ite_eq_right hx, indicator_of_notMem hy, indicator_of_notMem (mt mem_up hx)]
      split_ifs <;> norm_num


private theorem mon {v : ℝ → ℝ}
    (h : ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x) : Monotone v :=
  fun _ _ hxy => sub_nonneg.mp ((abs_nonneg _).trans (h _ _ hxy))

theorem decomposition (hf : VarLE f A) :
    ∃ v w : ℝ → ℝ, Monotone v ∧ Monotone w ∧ f = v - w := by
  obtain ⟨v, -, h⟩ := hf
  refine ⟨v, v - f, mon h, fun x y hxy => ?_, by abel⟩
  simp only [Pi.sub_apply]
  linarith [(le_abs_self _).trans (h _ _ hxy)]

theorem measurable (hf : VarLE f A) : Measurable f := by
  obtain ⟨_, _, hv, hw, rfl⟩ := hf.decomposition
  exact hv.measurable.sub hw.measurable

theorem ae_cont (hf : VarLE f A) : ∀ᵐ x, ContinuousAt f x := by
  have aux {v : ℝ → ℝ} (hv : Monotone v) : ∀ᵐ x, ContinuousAt v x :=
    ae_iff.mpr (hv.countable_not_continuousAt.measure_zero volume)
  obtain ⟨_, _, hv, hw, rfl⟩ := hf.decomposition
  exact ((aux hv).and (aux hw)).mono fun _ h => h.1.sub h.2

private theorem delta_aux {v : ℝ → ℝ} (hv : Monotone v)
    (hb : ∀ x, v x ∈ Icc 0 A) {s t : ℝ} (hst : s ≤ t) :
    Integrable (fun x => v (x+t) - v (x+s)) ∧
    (∫ x, v (x+t) - v (x+s)) ≤ A * (t-s) := by
  have iv (s a b : ℝ) : IntervalIntegrable (fun x => v (x+s)) volume a b := by
    exact (show Monotone (fun x => v (x+s)) from
      fun _ _ h => hv (by gcongr)).intervalIntegrable
  have jv (a b) : IntervalIntegrable v volume a b := hv.intervalIntegrable
  have bound (a b) : (∫ x in a..b, v (x+t) - v (x+s)) ≤ A * (t-s) := by
    rw [intervalIntegral.integral_sub (iv t a b) (iv s a b),
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (jv (a+s) (a+t)) (jv _ (b+t))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (jv (a+s) (b+s)) (jv _ (b+t))
    have h₃ : 0 ≤ ∫ x in a+s..a+t, v x :=
      intervalIntegral.integral_nonneg (by gcongr) (fun x _ => (hb x).1)
    have h₄ := intervalIntegral.integral_mono_on
      (show b+s ≤ b+t by gcongr) (jv _ _) intervalIntegrable_const
      (fun x _ => (hb x).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₄
    linarith
  have hi : Integrable (fun x => v (x+t) - v (x+s)) := by
    apply integrable_of_intervalIntegral_norm_bounded (A * (t-s))
      (fun _ => ((iv t _ _).sub (iv s _ _)).1)
      tendsto_neg_atTop_atBot tendsto_id
    have nn (x : ℝ) : 0 ≤ v (x+t) - v (x+s) := sub_nonneg.mpr (hv (by gcongr))
    exact Eventually.of_forall fun i => by simpa [abs_of_nonneg (nn _)] using bound (-i) i
  exact ⟨hi, le_of_tendsto' (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) fun i => bound _ _⟩

theorem delta (hf : VarLE f A) (t : ℝ) :
    Integrable (fun x => |f (x+t) - f x|) ∧
    (∫ x, |f (x+t) - f x|) ≤ A * |t| := by
  have hm := hf.measurable
  obtain ⟨v, hb, h⟩ := hf
  obtain ⟨hi, hi'⟩ := delta_aux (mon h) hb
    (show min t 0 ≤ max t 0 from (min_le_left ..).trans (le_max_left ..))
  have he (x : ℝ) : |f (x+t) - f x| ≤ v (x+max t 0) - v (x+min t 0) := by
    rcases le_total 0 t with ht|ht
    · rw [max_eq_left ht, min_eq_right ht, add_zero]
      exact h _ _ (by linarith)
    · rw [max_eq_right ht, min_eq_left ht, add_zero, abs_sub_comm]
      exact h _ _ (by linarith)
  have hint : Integrable (fun x => |f (x+t) - f x|) := by
    refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simpa using he x
  rw [show max t 0 - min t 0 = |t| by rw [max_sub_min_eq_abs, zero_sub, abs_neg]] at hi'
  exact ⟨hint, (integral_mono hint hi he).trans hi'⟩

theorem bounded (hf : VarLE f A) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  refine ⟨A + |f 0|, add_nonneg hf.nonneg (abs_nonneg _), fun x => ?_⟩
  obtain ⟨v, hv, h⟩ := hf
  have hd {x y} (hxy : x ≤ y) : |f y - f x| ≤ A :=
    (h x y hxy).trans ((sub_le_self _ (hv x).1).trans (hv y).2)
  have : |f x - f 0| ≤ A := by
    rcases le_total 0 x with hx|hx
    · exact hd hx
    · rw [abs_sub_comm]; exact hd hx
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

end VarLE
end OAI.Analysis.Langlands.Age
