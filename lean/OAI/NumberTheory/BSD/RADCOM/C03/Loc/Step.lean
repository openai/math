module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist

/-!
# Transition maps of a place

The maps `step s t A` are functorial in A, compose on ordered indices,
and are mono on bundles (the corresponding inclusion). The `incoming`
and `outgoing` maps specialize to unshifted target resp. source.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

-- All API here is for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (s t h : ℝ) {A B : W.C.Ob}

/-! ## Typing -/

@[simp, wt] theorem src_step (A) : (v.step s t A).src = v.shift s A := by
  rw [step, shift, src_mul, W.src_incl_bundle, src_id]

@[simp, wt] theorem tgt_step (A) : (v.step s t A).tgt = v.shift t A := by
  rw [step, shift, tgt_mul, W.tgt_incl_bundle, tgt_id]

theorem step_on (A) : v.step s t A :ₒ v.shift s A ⟶ v.shift t A := by wt

theorem incoming_eq (A) :
    v.incoming h A = v.step (-h) 0 A := by
  rw [step, v.zero]; rfl

theorem outgoing_eq (A) :
    v.outgoing h A = v.step 0 h A := by
  rw [step, v.zero]; rfl

@[simp, wt] theorem src_incoming (A) : (v.incoming h A).src = v.shift (-h) A := by
  rw [incoming_eq]; wt

@[simp, wt] theorem tgt_incoming (A) : (v.incoming h A).tgt = A := by
  rw [incoming_eq]; wt

theorem incoming_on (A) : v.incoming h A :ₒ v.shift (-h) A ⟶ A := by wt

@[simp, wt] theorem src_outgoing (A) : (v.outgoing h A).src = A := by
  rw [outgoing_eq]; wt

@[simp, wt] theorem tgt_outgoing (A) : (v.outgoing h A).tgt = v.shift h A := by
  rw [outgoing_eq]; wt

theorem outgoing_on (A) : v.outgoing h A :ₒ A ⟶ v.shift h A := by wt

/-! ## Natural transformations -/

@[simp] theorem step_self (A) :
    v.step s s A = (v.shift s A).id := by
  rw [step, W.incl_self (v.bundle_line _), shift, id_mul]

@[simp] theorem incoming_zero (A) :
    v.incoming 0 A = A.id := by rw [incoming_eq, neg_zero, step_self, shift_zero]

@[simp] theorem outgoing_zero (A) :
    v.outgoing 0 A = A.id := by rw [outgoing_eq, step_self, shift_zero]

theorem step_nat {f} (hf : f :ₒ A ⟶ B) :
    v.step s t B ⊚ v.shiftArr s f = v.shiftArr t f ⊚ v.step s t A := by
  rwₒ [step, step, shiftArr, shiftArr, ← comp_mul_comp, ← comp_mul_comp,
    comp_id, id_comp, id_comp, comp_id]

theorem incoming_nat {f} (hf : f :ₒ A ⟶ B) :
    v.incoming h B ⊚ v.shiftArr (-h) f = f ⊚ v.incoming h A := by
  rw [incoming_eq, incoming_eq, v.step_nat _ _ hf, shiftArr_zero]

theorem outgoing_nat {f} (hf : f :ₒ A ⟶ B) :
    v.outgoing h B ⊚ f = v.shiftArr h f ⊚ v.outgoing h A := by
  rw [outgoing_eq, outgoing_eq, ← v.step_nat _ _ hf, shiftArr_zero]

theorem shiftArr_step (A) :
    v.shiftArr h (v.step s t A) = v.step (h+s) (h+t) A := by
  rw [step, step, shiftArr_mul, ← v.incl_shift, shift_line, shift_line]

theorem step_mul (A B : W.C.Ob) :
    v.step s t (A * B) = v.step s t A * B.id := by
  rw [step, id_mul, ← mul_assoc]
  rfl

theorem mul_step (A B : W.C.Ob) :
    v.step s t (A * B) = A.id * v.step s t B := by
  rw [step, step, id_mul, ← mul_assoc, ← mul_assoc,
      (W.incl_bundle_on ..).mul_comm (v.central_line s) (v.central_line t) A.id]

theorem step_shift (w : W.Place) (h) (A) :
    v.step s t (w.shift h A) = w.shiftArr h (v.step s t A) :=
  v.mul_step s t _ _

theorem incoming_mul (A B : W.C.Ob) :
    v.incoming h (A * B) = v.incoming h A * B.id := by
  rw [incoming_eq, step_mul, incoming_eq]

theorem mul_incoming (A B : W.C.Ob) :
    v.incoming h (A * B) = A.id * v.incoming h B := by
  rw [incoming_eq, mul_step, incoming_eq]

theorem incoming_shift (w : W.Place) (k) (A) :
    v.incoming h (w.shift k A) = w.shiftArr k (v.incoming h A) :=
  v.mul_incoming h _ _

theorem outgoing_mul (A B : W.C.Ob) :
    v.outgoing h (A * B) = v.outgoing h A * B.id := by
  rw [outgoing_eq, step_mul, outgoing_eq]

theorem mul_outgoing (A B : W.C.Ob) :
    v.outgoing h (A * B) = A.id * v.outgoing h B := by
  rw [outgoing_eq, mul_step, outgoing_eq]

theorem outgoing_shift (w : W.Place) (k) (A) :
    v.outgoing h (w.shift k A) = w.shiftArr k (v.outgoing h A) :=
  v.mul_outgoing h _ _

theorem shiftArr_incoming (A) :
    v.shiftArr s (v.incoming h A) = v.step (s-h) s A := by
  rw [incoming_eq, shiftArr_step, add_zero, sub_eq_add_neg]

theorem shiftArr_outgoing (A) :
    v.shiftArr s (v.outgoing h A) = v.step s (s+h) A := by
  rw [outgoing_eq, shiftArr_step, add_zero]

theorem outgoing_eq_shiftArr (A) :
    v.outgoing h A = v.shiftArr h (v.incoming h A) := by
  rw [outgoing_eq, shiftArr_incoming, sub_self]

theorem step_eq_incoming (A) :
    v.step s t A = v.incoming (t-s) (v.shift t A) := by
  rw [incoming_shift, shiftArr_incoming, sub_sub_cancel]

theorem step_eq_outgoing (A) :
    v.step s t A = v.outgoing (t-s) (v.shift s A) := by
  rw [outgoing_shift, shiftArr_outgoing, add_sub_cancel]

theorem below_line_neg {h} (p : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  rw [← v.zero]
  exact v.mono (neg_nonpos.mpr p)

theorem below_line_pos {h} (p : 0 ≤ h) : W.Below 1 (v.line h) := by
  rw [← v.zero]
  exact v.mono p

theorem step_one :
    v.step s t 1 = W.incl (v.line s) (v.line t) := by
  rw [step, id_one, mul_one]

theorem incoming_one :
    v.incoming h 1 = W.incl (v.line (-h)) 1 := by
  rw [incoming, id_one, mul_one]

theorem outgoing_one :
    v.outgoing h 1 = W.incl 1 (v.line h) := by
  rw [outgoing, id_one, mul_one]

variable {s t h}

/-! ## Ordered transitions -/

theorem step_comp (p : s ≤ t) {u} (q : t ≤ u) (A) :
    v.step t u A ⊚ v.step s t A = v.step s u A := by
  rwₒ [step, step, step, ← comp_mul_comp, (v.mono q).incl_incl (v.mono p), comp_id]

theorem incoming_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.incoming (h+k) A = v.incoming h A ⊚ v.shiftArr (-h) (v.incoming k A) := by
  rw [shiftArr_incoming, incoming_eq, incoming_eq,
      step_comp v (sub_le_self _ q) (neg_nonpos.mpr p),
      neg_add, sub_eq_add_neg]

theorem outgoing_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.outgoing (h+k) A = v.shiftArr h (v.outgoing k A) ⊚ v.outgoing h A := by
  rw [shiftArr_outgoing, outgoing_eq, outgoing_eq, step_comp v p (le_add_of_nonneg_right q)]

theorem eta_step (p : s ≤ t) (A) :
    W.η.arr (v.step s t A) = (W.η.ob A).id := by
  rwₒ [step, W.η.arr_mul, (v.mono p).eta_incl, W.η.arr_idT,
      eta_line, id_one, one_mul]

theorem eta_incoming (p : 0 ≤ h) (A) :
    W.η.arr (v.incoming h A) = (W.η.ob A).id := by
  rw [incoming_eq, v.eta_step (neg_nonpos.mpr p)]

theorem eta_outgoing (p : 0 ≤ h) (A) :
    W.η.arr (v.outgoing h A) = (W.η.ob A).id := by
  rw [outgoing_eq, v.eta_step p]

theorem shift_mono (p : s ≤ t) (a : W.Bundle A) :
    W.Below (v.shift s A) (v.shift t A) :=
  (v.mono p).mul a.below

theorem step_eq_incl (p : s ≤ t) (a : W.Bundle A) :
    v.step s t A = W.incl (v.shift s A) (v.shift t A) := by
  rw [shift, shift, (v.mono p).incl_mul a.below, W.incl_self a]
  rfl

theorem below_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below (v.shift (-h) A) A := by
  simpa only [shift_zero] using v.shift_mono (neg_nonpos.mpr p) a

theorem below_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below A (v.shift h A) := by
  simpa only [shift_zero] using v.shift_mono p a

theorem incoming_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.incoming h A = W.incl (v.shift (-h) A) A := by
  rw [incoming_eq, v.step_eq_incl (neg_nonpos.mpr p) a, shift_zero]

theorem outgoing_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.outgoing h A = W.incl A (v.shift h A) := by
  rw [outgoing_eq, v.step_eq_incl p a, shift_zero]

@[wt] theorem mono_step (p : s ≤ t) (a : W.Bundle A) :
    (v.step s t A).Mono := by
  rw [v.step_eq_incl p a]
  exact (v.shift_mono p a).mono_incl

@[wt] theorem mono_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    (v.incoming h A).Mono := by
  rw [incoming_eq]
  exact v.mono_step (neg_nonpos.mpr p) a

@[wt] theorem mono_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    (v.outgoing h A).Mono := by
  rw [outgoing_eq]
  exact v.mono_step p a

/-! ## Off-range bookkeeping -/

theorem line_le_line_iff : W.Below (v.line s) (v.line t) ↔ s ≤ t := by
  refine ⟨fun h => ?_, v.mono⟩
  have e := h.d_le
  rwa [v.d_line, v.d_line, mul_le_mul_iff_right₀ v.pos] at e

theorem step_eq_zero_of_lt (p : t < s) (A) :
    v.step s t A = (v.shift s A).zero (v.shift t A) := by
  rw [step, incl, lift, dite_eq_right, zero_mul_arr]
  · rw [shift, shift, src_id, tgt_id]
  exact fun h => p.not_ge (v.line_le_line_iff.mp ⟨h⟩)

theorem incoming_of_neg (p : h < 0) (A) :
    v.incoming h A = (v.shift (-h) A).zero A := by
  rw [incoming_eq, v.step_eq_zero_of_lt (neg_pos.mpr p), shift_zero]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
