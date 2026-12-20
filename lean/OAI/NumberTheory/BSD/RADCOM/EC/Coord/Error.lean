module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Entropic error term for adapted jets -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

def jetErr (a x : ℝ) : ℝ := x * (1 + Real.log (a/x))

variable {a b x y : ℝ}

@[simp] lemma jetErr_zero (a : ℝ) : jetErr a 0 = 0 := by simp [jetErr]
@[simp] lemma jetErr_self (a : ℝ) : jetErr a a = a := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [jetErr, ha]

lemma jetErr_scale (t a x : ℝ) :
    jetErr (t * a) (t * x) = t * jetErr a x := by
  by_cases ht : t = 0
  · simp [ht]
  unfold jetErr
  rw [mul_div_mul_left _ _ ht, mul_assoc]

lemma jetErr_lower (hx : 0 ≤ x) (ha : x ≤ a) : x ≤ jetErr a x := by
  obtain rfl|h := hx.eq_or_lt
  · simp
  unfold jetErr
  have := Real.log_nonneg ((one_le_div h).mpr ha)
  rw [mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg hx this)

lemma jetErr_nonneg (hx : 0 ≤ x) (ha : x ≤ a) : 0 ≤ jetErr a x :=
  hx.trans (jetErr_lower hx ha)

lemma jetErr_upper (hx : 0 ≤ x) (ha : 0 < a) : jetErr a x ≤ a := by
  obtain rfl|h := hx.eq_or_lt
  · simpa using ha.le
  unfold jetErr
  rw [← le_div_iff₀' h]
  linarith [Real.log_le_sub_one_of_pos (div_pos ha h)]

lemma jetErr_diff (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    jetErr b x - jetErr a x = x * Real.log (b/a) := by
  by_cases hx : x = 0
  · simp [hx]
  unfold jetErr
  rw [Real.log_div hb.ne' hx, Real.log_div ha.ne' hx, Real.log_div hb.ne' ha.ne']
  ring

lemma jetErr_mono (hx : 0 ≤ x) (hxy : x ≤ y) (ha : y ≤ a) :
    jetErr a x ≤ jetErr a y := by
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  have hy := hx.trans_lt h
  have ha' := hy.trans_le ha
  have hl := Real.log_nonneg ((one_le_div hy).mpr ha)
  calc jetErr a x
    _ = jetErr y x + x * Real.log (a/y) := by linarith [jetErr_diff hy ha' x]
    _ ≤ y + y * Real.log (a/y) :=
      add_le_add (jetErr_upper hx hy) (mul_le_mul_of_nonneg_right hxy hl)
    _ = jetErr a y := by unfold jetErr; ring

lemma jetErr_mono_left (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) :
    jetErr a x ≤ jetErr b x := by
  rw [← sub_nonneg, jetErr_diff ha (ha.trans_le hab)]
  exact mul_nonneg hx (Real.log_nonneg ((one_le_div ha).mpr hab))

lemma jetErr_add_left_le (hx : 0 ≤ x) (ha : x ≤ a) (hb : 0 ≤ b) :
    jetErr (a+b) x ≤ jetErr a x + b := by
  obtain rfl|h := hx.eq_or_lt
  · simpa using hb
  have ha' := h.trans_le ha
  have he := add_pos_of_pos_of_nonneg ha' hb
  rw [← sub_le_iff_le_add', jetErr_diff ha' he]
  calc x * Real.log ((a+b)/a)
    _ ≤ x * (b/a) := by
      apply mul_le_mul_of_nonneg_left _ hx
      refine (Real.log_le_sub_one_of_pos (div_pos he ha')).trans ?_
      rw [add_div, div_self ha'.ne', add_sub_cancel_left]
    _ ≤ a * (b/a) := mul_le_mul_of_nonneg_right ha (div_nonneg hb ha'.le)
    _ = b := mul_div_cancel₀ _ ha'.ne'

open Filter Topology

lemma jetErr_eq (ha : a ≠ 0) (x : ℝ) :
    jetErr a x = x * (1 + Real.log a) - x * Real.log x := by
  by_cases hx : x = 0
  · simp [hx]
  unfold jetErr
  rw [Real.log_div ha hx]
  ring

lemma jetErr_tendsto {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 x)) (ha : a ≠ 0) :
    Tendsto (fun i => jetErr (f i) (g i)) l (𝓝 (jetErr a x)) := by
  rw [jetErr_eq ha]
  refine ((hg.mul (tendsto_const_nhds.add (hf.log ha))).sub
    ((Real.continuous_mul_log.tendsto _).comp hg)).congr' ?_
  filter_upwards [hf.eventually_ne ha] with i hi
  exact (jetErr_eq hi _).symm

lemma continuous_jetErr (a : ℝ) : Continuous (jetErr a) := by
  by_cases ha : a = 0
  · rw [show jetErr a = id by funext; simp [ha, jetErr]]
    exact continuous_id
  exact continuous_iff_continuousAt.mpr fun _ =>
    jetErr_tendsto tendsto_const_nhds tendsto_id ha

end OAI.NumberTheory.BSD.RADCOM
