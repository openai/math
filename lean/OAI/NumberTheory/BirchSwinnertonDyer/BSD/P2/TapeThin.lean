module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Real
open scoped Topology

namespace BSD.P2

/-- A thin sequence of boxes has positive shrinking thickness which is little-oh
of the (shrinking) bandwidth. -/
structure ThinBox (x : ℝ) (B : ℕ → FreqBox) : Prop where
  tendsto_x : Tendsto (fun n => (B n).x) atTop (𝓝 x)
  tendsto_len : Tendsto (fun n => (B n).len) atTop (𝓝 0)
  tendsto_ratio : Tendsto (fun n => (B n).h / (B n).len) atTop (𝓝 0)

namespace ThinBox

open FreqBox

variable {x : ℝ} {B : ℕ → FreqBox} (h : ThinBox x B)
include h

lemma tendsto_y : Tendsto (fun n => (B n).y) atTop (𝓝 x) := by
  simpa [len] using h.tendsto_len.add h.tendsto_x

lemma tendsto_h : Tendsto (fun n => (B n).h) atTop (𝓝 0) := by
  have t := h.tendsto_ratio.mul h.tendsto_len
  simpa [fun n => div_mul_cancel₀ (B n).h (B n).len_pos.ne'] using t

lemma tendsto_μ : Tendsto (fun n => (B n).μ) atTop (𝓝 0) := by
  simpa [μ] using h.tendsto_h.mul h.tendsto_len

lemma tendsto_ν : Tendsto (fun n => (B n).ν) atTop (𝓝 0) := by
  simpa [ν] using h.tendsto_h.mul (h.tendsto_y.rexp.sub h.tendsto_x.rexp)

lemma tendsto_ν_div_μ : Tendsto (fun n => (B n).ν / (B n).μ) atTop (𝓝 (exp x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h.tendsto_x.rexp h.tendsto_y.rexp ?_ ?_
  · intro n
    exact (le_div_iff₀' (B n).μ_pos).mpr (B n).μ_mul_exp_le_ν
  · intro n
    exact (div_le_iff₀' (B n).μ_pos).mpr (B n).ν_le_μ_mul_exp

lemma tendsto_h_sq_div_μ : Tendsto (fun n => (B n).h ^ 2 / (B n).μ) atTop (𝓝 0) := by
  refine h.tendsto_ratio.congr' (Eventually.of_forall fun n => ?_)
  simpa [μ, pow_two] using (mul_div_mul_left _ _ (B n).pos.ne').symm

lemma tendsto_h_mul_inv :
    Tendsto (fun n => (B n).h * (B n).len⁻¹) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using h.tendsto_ratio

lemma tendsto_cost_factor (w c : ℝ) :
    Tendsto (fun n => (B n).ν * (w + c * (B n).h * (B n).len⁻¹) / (B n).μ)
      atTop (𝓝 (exp x * w)) := by
  have t := h.tendsto_ν_div_μ.mul
    ((h.tendsto_h_mul_inv.const_mul c).const_add w)
  simp only [mul_zero, add_zero, div_mul_eq_mul_div] at t
  simpa only [mul_assoc] using t

lemma trans (t : ℝ) : ThinBox (x + t) (fun n => (B n).trans t) where
  tendsto_x := h.tendsto_x.add_const _
  tendsto_len := by simpa using h.tendsto_len
  tendsto_ratio := by simpa using h.tendsto_ratio

lemma subseq {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) : ThinBox x (B ∘ f) :=
  ⟨h.tendsto_x.comp hf, h.tendsto_len.comp hf, h.tendsto_ratio.comp hf⟩

end ThinBox

namespace FreqBox

def testBox (x : ℝ) (n : ℕ) : FreqBox :=
  ofLen x (n+2 : ℝ)⁻¹ ((n+2 : ℝ)⁻¹ ^ 2)
    (by positivity) (by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

variable (x : ℝ) (n : ℕ)

@[simp] lemma testBox_x : (testBox x n).x = x := rfl
lemma testBox_h : (testBox x n).h = (n+2 : ℝ)⁻¹ ^ 2 := rfl
lemma testBox_len : (testBox x n).len = (n+2 : ℝ)⁻¹ := ofLen_len ..

lemma testBox_trans (t : ℝ) : (testBox x n).trans t = testBox (x+t) n := by
  ext <;> simp [testBox, add_right_comm]

lemma testBox_thin : ThinBox x (testBox x) := by
  have t : Tendsto (fun n : ℕ => (n+2 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨tendsto_const_nhds, by simpa only [testBox_len], ?_⟩
  refine t.congr' (Eventually.of_forall fun n => ?_)
  simp only [testBox_len, testBox_h, pow_two]
  exact (mul_div_cancel_right₀ _ (by positivity)).symm

end FreqBox

namespace ThinBox

open FreqBox

variable {x : ℝ} {B : ℕ → FreqBox}

/-- Enlarge a thin pulse a little, for compact containment. -/
lemma enlarge (h : ThinBox x B) :
    ∃ C : ℕ → FreqBox, ThinBox x C ∧ Tendsto (fun n => (C n).μ / (B n).μ) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, (C n).x < (B n).x ∧ (B n).y < (C n).y ∧ (B n).h < (C n).h := by
  let l (n : ℕ) := (B n).len
  let k (n : ℕ) := 1 + l n
  have kl (n) : 1 < k n := lt_add_of_pos_right _ (B n).len_pos
  have kp (n) : 0 < k n := zero_lt_one.trans (kl n)
  have tk : Tendsto k atTop (𝓝 1) := by simpa using h.tendsto_len.const_add 1
  have tl : Tendsto l atTop (𝓝 0) := h.tendsto_len
  have tl' := tl.mul tk
  rw [zero_mul] at tl'
  have ev := tl'.eventually (gt_mem_nhds (show (0 : ℝ) < 0.54 by norm_num))
  let C (n : ℕ) : FreqBox :=
    if h' : l n * k n < 0.54 then ofLen ((B n).x - l n ^ 2 / 2)
      (l n * k n) ((B n).h * k n) (mul_pos (B n).len_pos (kp _))
      h'.le (mul_pos (B n).pos (kp _))
    else B n
  refine ⟨C, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have t := h.tendsto_x.sub ((tl.pow 2).div_const 2)
    norm_num at t
    refine t.congr' (ev.mono fun n hn => ?_)
    simp [C, hn]
  · refine tl'.congr' (ev.mono fun n hn => ?_)
    simp [C, hn]
  · refine h.tendsto_ratio.congr' (ev.mono fun n hn => ?_)
    simp [C, hn, mul_div_mul_right _ _ (kp n).ne', l]
  · have t := tk.pow 2
    rw [one_pow] at t
    refine t.congr' (ev.mono fun n hn => ?_)
    dsimp only
    rw [eq_div_iff (B n).μ_pos.ne']
    simp [μ, C, hn, l]
    ring
  · refine ev.mono fun n hn => ?_
    have p : 0 < l n ^ 2 := sq_pos_of_pos (B n).len_pos
    simp only [C, hn, ↓reduceDIte, ofLen_x, ofLen_y, ofLen_h]
    refine ⟨sub_lt_self _ (half_pos p), ?_, lt_mul_of_one_lt_right (B n).pos (kl n)⟩
    have e : l n = (B n).y - (B n).x := rfl
    dsimp only [k]
    linarith only [p, e]

end ThinBox
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
