module
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Bounded extremal slopes
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-- The whole-object slopes are within [-C,C], formulated by cut bounds.
No assertion about slopes on arbitrary subintervals. -/
structure Bounded (D : Degree L) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower {x} : D.reg x → D.d x - D.d ⊤ ≤ C * (total L - len x)
  upper {x} : D.reg x → D.d x ≤ C * len x

variable {D : Degree L} {C C' s : ℝ}

lemma Bounded.mono (h : D.Bounded C) (hC : C ≤ C') : D.Bounded C' :=
  ⟨h.nonneg.trans hC,
   fun hx => (h.lower hx).trans (mul_le_mul_of_nonneg_right hC
      (sub_nonneg.mpr (len_le_total _))),
   fun hx => (h.upper hx).trans (mul_le_mul_of_nonneg_right hC (len_nonneg _))⟩

lemma Bounded.call (h : D.Bounded C) (hs : C ≤ s) : D.call s = 0 :=
  le_antisymm (D.call_le fun _ hx => sub_nonpos.mpr ((h.mono hs).upper hx)) (D.call_nonneg _)

lemma Bounded.put (h : D.Bounded C) (hs : s ≤ -C) : D.put s = 0 := by
  apply le_antisymm _ (D.put_nonneg _)
  rw [put_eq, sub_add, sub_nonpos]
  exact D.call_le fun _ hx => by linarith [(h.mono (show C ≤ -s by linarith)).lower hx]

lemma Bounded.opt_bot (h : D.Bounded C) (hs : C ≤ s) : D.Opt s ⊥ := by
  simp [opt_iff, h.call hs]

lemma Bounded.opt_top (h : D.Bounded C) (hs : s ≤ -C) : D.Opt s ⊤ := by
  have e := h.put hs
  rw [put_eq] at e
  rw [opt_iff]
  exact ⟨D.reg_top, by rw [len_top]; linarith⟩

lemma bounded_iff_calls : D.Bounded C ↔ 0 ≤ C ∧ D.put (-C) = 0 ∧ D.call C = 0 := by
  refine ⟨fun h => ⟨h.nonneg,h.put le_rfl,h.call le_rfl⟩, ?_⟩
  rintro ⟨hC,hp,hc⟩
  rw [put_eq] at hp
  exact ⟨hC, fun hx => by linarith [D.le_call hx (-C)], fun hx => by linarith [D.le_call hx C]⟩

lemma Bounded.d_top (h : D.Bounded C) : |D.d ⊤| ≤ C * total L := by
  have lo := h.lower D.reg_bot
  have hi := h.upper D.reg_top
  simp only [Degree.d_bot, len_bot, len_top] at lo hi
  exact abs_le.mpr ⟨by linarith, hi⟩

lemma bounded_zero : (0 : Degree L).Bounded 0 :=
  ⟨le_rfl, by simp, by simp⟩

/-- Add an error bounded relative to either endpoint. -/
lemma Bounded.addError (h : D.Bounded C) {E : Degree L} (hC : 0 ≤ C')
    (hr : ∀ x, E.reg x → D.reg x)
    (hu : ∀ x, E.reg x → E.d x - D.d x ≤ C' * len x)
    (hl : ∀ x, E.reg x → (E.d x - D.d x) - (E.d ⊤ - D.d ⊤) ≤ C' * (total L - len x)) :
    E.Bounded (C + C') :=
  ⟨add_nonneg h.nonneg hC,
   fun hx => by linarith [h.lower (hr _ hx), hl _ hx],
   fun hx => by linarith [h.upper (hr _ hx), hu _ hx]⟩

lemma Bounded.shift (h : D.Bounded C) (t : ℝ) : (D.shift t).Bounded (C + |t|) := by
  refine h.addError (abs_nonneg _) (fun _ => id) ?_ ?_
  · intro x hx
    rw [d_shift D hx, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (len_nonneg _)
  · intro x hx
    rw [d_shift D hx, d_shift _ D.reg_top, len_top]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs t)
      (sub_nonneg.mpr (len_le_total x))]

lemma Bounded.scale (h : D.Bounded C) {t : ℝ} (ht : 0 ≤ t) : (D.scale t).Bounded (t * C) := by
  refine ⟨mul_nonneg ht h.nonneg, fun hx => ?_, fun hx => ?_⟩
  · rw [d_scale _ ht, d_scale _ ht, ← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower hx) ht
  · rw [d_scale _ ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.upper hx) ht

lemma Bounded.transfer {M : Type*} [RankLat M] {E : Degree M}
    (h : D.Bounded C) (f : M → L) (ftop : f ⊤ = ⊤) (flen : ∀ x, len (f x) = len x)
    (hmatch : ∀ x, E.reg x → D.reg (f x) ∧ D.d (f x) = E.d x) :
    E.Bounded C := by
  have em : total L = total M := by simpa [ftop] using flen ⊤
  have et : D.d ⊤ = E.d ⊤ := by simpa [ftop] using (hmatch _ E.reg_top).2
  refine ⟨h.nonneg, fun hx => ?_, fun hx => ?_⟩
  · rw [← (hmatch _ hx).2, ← et, ← em, ← flen]
    exact h.lower (hmatch _ hx).1
  · rw [← (hmatch _ hx).2, ← flen]
    exact h.upper (hmatch _ hx).1

end OAI.NumberTheory.BSD.Degree
