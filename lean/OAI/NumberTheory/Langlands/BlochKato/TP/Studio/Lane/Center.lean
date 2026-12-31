module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Thin.Refocus
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Template

/-!
# Positive refocus after translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Lane

open Real

local notation "w" => cone (1/4)
local notation "W" => cone 500

def tr (z : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x-z)

def Center (X : Set ℝ) (k : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ z r, Good r →
    ∃ d : ℝ → ℂ, (∀ t ∈ X, t ≠ 0 → d t = 0) ∧
      ∀ f : ℝ → ℝ, (∀ j, JetBound w (j+k) f (r j)) →
        ∃ g, 0 ≤ g ∧ (∀ j, JetBound W j g (C j * exp (w z) * r j)) ∧
          ∀ t ∈ X, pick (tr z g) t = pick f t + d t

private theorem undo (f : ℝ → ℝ) (z t : ℝ) :
    Complex.exp (Complex.I*t*z) * pick (tr (-z) f) t = pick f t := by
  rw [← pick_translate]
  simp [tr]

theorem center {X : Set ℝ} (h : Thin X) (simple : Masks.Simple) :
    ∃ k C, (∀ j, 0 ≤ C j) ∧ Center X k C := by
  obtain ⟨k,c,hc,re⟩ := h.refocus simple (by norm_num : (1:ℝ) ≤ 500)
  obtain ⟨H, rh, -, lo, kill⟩ := h.template (by norm_num : (0:ℝ) < 500)
  refine ⟨k, fun j => c j + c 0 * rapidSize W j H,
    fun j => add_nonneg (hc _) (mul_nonneg (hc _) (rh.nonneg _)), fun z r hr => ?_⟩
  let D j := c j * exp (w z) * r j
  have d0 : 0 ≤ D 0 := mul_nonneg (mul_nonneg (hc _) (exp_pos _).le) (hr.nonneg _)
  refine ⟨fun t => Complex.exp (Complex.I*t*z) * pick (D 0 • H) t,
    fun t ht nz => by beta_reduce; rw [pick_smul, kill t ht nz, mul_zero, mul_zero], fun f hf => ?_⟩
  have tr_bd (j) : JetBound w (j+k) (tr (-z) f) (exp (w z) * r j) := by
    simpa only [cone,abs_neg] using! (hf j).translate (by norm_num) (-z)
  obtain ⟨g,pg,bg⟩ := re _ (fun j => ⟨_, (tr_bd j).lower (Nat.le_add_right j k)⟩)
  have bd (j) : JetBound W j g (D j) :=
    (bg j).weaken ((mul_le_mul_of_nonneg_left (tr_bd j).size_le (hc _)).trans_eq
      (mul_assoc ..).symm)
  refine ⟨g + D 0 • H, fun x => ?_, fun j => ?_, fun t ht => ?_⟩
  · change 0 ≤ g x + D 0 * H x
    have l := mul_le_mul_of_nonneg_left (lo x) d0
    rw [mul_comm _ (exp _)] at l
    have b := (bd 0).le x
    rw [norm_eq_abs] at b
    linarith [neg_le_abs (g x)]
  · apply ((bd j).add ((rh.bound j).smul _)).weaken
    rw [abs_of_nonneg d0, add_mul, add_mul]
    refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr.mono (Nat.zero_le j))
        (mul_nonneg (hc _) (exp_pos _).le)) (rh.nonneg _)) (le_of_eq ?_))
    ring
  · unfold tr
    rw [pick_translate, Rapid.pick_add (fun j => ⟨_, bd j⟩) (rh.smul _) (by norm_num),
      pg t ht, mul_add, undo]

end Lane

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
