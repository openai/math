module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Laws
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Graph laws, dilation and scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

namespace General

variable {K : Type} [Field K] {F : Frame} [Copies F] {W : Web F}
  [Lat W] [Blocks W] {A : Powers F} {g : Plots K W A} {t : ℝ}

lemma Laws.scaled [RescaleAPI.{1}] (h : Laws t g) (c : ℝ) :
    Laws (Rescale.factor c * t) (fun a => scalePt c (g a)) where
  range a := by
    obtain ⟨l,u⟩ := h.range a
    refine ⟨?_, u⟩
    change anchor (-(_ * t) / Rescale.factor c) ≤ g a
    rwa [neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
  shape a := by
    rw [Scaled.size_eq, Scaled.len_eq, mul_pow, val_scalePt, h.shape]
    ring
  axes a ha := by
    apply Rescale.ext
    rw [Scaled.val_stack, val_scalePt, h.axes a ha]
    congr 1
    funext i
    split
    · rw [Scaled.val_anchor, neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
    · rfl
  sum _ _ _ _ _ _ _ hu := Rescale.ext (h.sum _ _ _ _ _ _ _ hu)
  cyl _ _ _ _ _ _ _ hu := Rescale.ext (h.cyl _ _ _ _ _ _ _ hu)
  swap _ _ _ _ _ hu := by
    apply Rescale.ext
    rw [Scaled.val_act, Scaled.val_mix, Scaled.val_pairStack,
      Scaled.val_anchor, neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
    exact h.swap _ _ _ _ _ hu

lemma Laws.dilated [Conic W] (h : Laws t g) {s : ℝ} (hs : 0 ≤ s) :
    Laws (s*t) (fun a => dil s (g a)) where
  range a := by
    obtain ⟨l,u⟩ := h.range a
    exact ⟨by simpa [dil_anchor hs] using dil_mono s l, by simpa using dil_mono s u⟩
  shape a := by rw [size_dil hs, mul_pow, len_dil hs, h.shape]; ring
  axes a ha := by
    rw [h.axes a ha, ← stack_dil]
    congr 1
    funext i
    split
    · rw [dil_anchor hs, mul_neg]
    · exact dil_zero _
  sum _ _ _ _ _ _ _ hu := by rw [h.sum _ _ _ _ _ _ _ hu, stack_dil, act_dil]
  cyl _ _ _ _ _ _ _ hu := by rw [h.cyl _ _ _ _ _ _ _ hu, ← act_dil, ← ten_dil, dil_zero]
  swap _ _ _ _ _ hu := by
    rw [h.swap _ _ _ _ _ hu, ← act_dil, ← mix_dil, pairStack, ← stack_dil, pairStack]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun i => ?_)))
    cases i
    · exact (dil_anchor hs _).trans (congrArg anchor (mul_neg ..))
    · exact dil_zero _

end General

variable {P : Type} {ν : P → ℝ} {K : Type} [Field K]
  {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}

variable [RescaleAPI.{1}] {A : Powers S.F}

namespace General

def Witness.scaled (c : ℝ)
    (w : Witness K v active S (Rescale.factor c * r) A) :
    Witness K v active (S.scaled c) r A := by
  have hf := Rescale.factor_pos c
  have hx := inv_nonneg.mpr hf.le
  exact {
    U := w.U
    fine := w.fine
    g a := scalePt c (dil (Rescale.factor c)⁻¹ (w.g a))
    laws := by simpa [hf.ne'] using (w.laws.dilated hx).scaled c
    rank a b := by
      rw [Scaled.len_eq, Scaled.val_sup, val_scalePt, val_scalePt, ← dil_sup, len_dil hx,
        mul_inv_cancel_left₀ hf.ne']
      exact w.rank a b
    bound a := by
      rw [Scaled.height, val_scalePt, S.h_dil hx, ← mul_assoc, ← WithTop.coe_mul,
        sq, mul_inv_cancel_right₀ hf.ne']
      refine (WT.mul_le hf.le (w.bound a)).trans_eq ?_
      rw [← WithTop.coe_mul]
      congr 1
      rw [Code.price, Code.price, div_mul_eq_div_div_swap, mul_left_comm, mul_div_cancel₀ _ hf.ne']
    spec p _ _ a b d t hp h ht hr := by
      apply Rescale.ext
      rw [Scaled.val_R, Scaled.val_R, Scaled.val_dil, Scaled.val_dil,
        val_scalePt, val_scalePt, dil_dil ht.le hx, dil_dil ht.le hx]
      apply w.spec _ _ _ _ _ hp h (mul_pos ht (inv_pos.mpr hf))
      rwa [mul_comm t, ← mul_assoc, mul_comm _ r, mul_inv_cancel_right₀ hf.ne']
  }

end General

theorem Has.scaled (h : Has K v active S) (c : ℝ) :
    Has K v active (S.scaled c) :=
  fun _ hr => ⟨((h _ (mul_pos (Rescale.factor_pos c) hr)).some.general.scaled c).witness⟩

end OAI.NumberTheory.BSD.RADCOM.Graph
