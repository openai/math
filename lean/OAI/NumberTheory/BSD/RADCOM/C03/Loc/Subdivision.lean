module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Subdivision of reductions

For `0 ≤ h ≤ k`:

* `down k h A` projects `red k A` onto `red h A`.
* `up h k A` maps the `(h-k)`-shift of `red h A` into `red k A`.
  It is monic for bundles.
* Both are tensors by `A.id` of their values on the unit.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h k : ℝ) {A B : W.C.Ob} {f : W.C.Arr}

/-! ## Down -/

@[simp, wt] theorem src_down (A) : (v.down h k A).src = v.red h A := v.src_reduce ..

@[wt] theorem epi_down (A) : (v.down h k A).Epi := v.epi_reduce ..

theorem down_mul (A B : W.C.Ob) :
    v.down h k (A * B) = v.down h k A * B.id := by
  rw [down, red_mul, reduce_mul, down]

theorem mul_down (A B : W.C.Ob) :
    v.down h k (A * B) = A.id * v.down h k B := by
  rw [down, mul_red, mul_reduce, down]

@[simp] theorem down_self (A) :
    v.down h h A = (v.red h A).id := v.reduce_red_self ..

theorem ker_down (A) :
    (v.down h k A).ker = v.power k (v.red h A) := v.ker_reduce ..

variable {h k}

@[wt] theorem tgt_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.down k h A).tgt = v.red h A := by
  rw [down, tgt_reduce, v.red_red_of_le p le]

theorem down_on (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.down k h A :ₒ v.red k A ⟶ v.red h A :=
  ⟨v.src_down .., v.tgt_down p le _⟩

theorem down_reduce (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.down k h A ⊚ v.reduce k A = v.reduce h A :=
  v.reduce_reduce_of_le p le A

theorem down_down (p : 0 ≤ h) (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    v.down k h A ⊚ v.down l k A = v.down l h A := by
  apply (v.epi_reduce l A).cancel (by wt) (by wt)
  rw [comp_assoc, v.down_reduce (p.trans le) le', v.down_reduce p le,
    v.down_reduce p (le.trans le')]

theorem down_redArr (p : 0 ≤ h) (le : h ≤ k) (hf : f :ₒ A ⟶ B) :
    v.down k h B ⊚ v.redArr k f = v.redArr h f ⊚ v.down k h A := by
  rw [down, ← v.redArr_reduce h (v.redArr_on k hf),
      v.redArr_redArr_of_le p le, down]

/-- For any arrow between the longer reductions, shortening the output
is automatically compatible with shortening the input. -/
theorem down_nat (h) (hf : f :ₒ v.red k A ⟶ v.red k B) :
    v.down k h B ⊚ f = v.redArr h f ⊚ v.down k h A :=
  (v.redArr_reduce h hf).symm

/-! ## Up and its defining law

In fact, with the choices for non-integral inclusions the defining
equation still holds off-range (when h > k the arrow is zero; when
h < 0 the smaller reduction is the identity). This is just for more
convenient typing and tensor identities.
-/

variable (h k)

private theorem up_ker (A) :
    (v.shiftArr (h-k) (v.reduce h A)).ker ≤
      (v.reduce k A ⊚ v.incoming (k-h) A).ker := by
  rw [← v.shiftCut_ker, ker_reduce]
  rcases lt_or_ge h 0 with n|p
  · rw [v.power_of_neg n, shiftCut_bot]
    exact bot_le
  have d : -(k-h) = h-k := neg_sub ..
  rwₒ [ker_comp, ker_reduce, ← map_le_iff_le_comap, ← d,
      v.map_incoming_shift _ (v.power_le ..)]
  rcases lt_or_ge k h with n|le
  · rw [v.power_of_neg (sub_neg.mpr n), Cut.bot_mul_cut]
    exact bot_le
  rw [← v.power_add (sub_nonneg.mpr le) p, sub_add_cancel]

omit [W.Strict] in
@[wt] theorem epi_shiftArr_of_epi {f : W.C.Arr} (e : f.Epi) :
    (v.shiftArr h f).Epi := (v.epi_shiftArr h).mpr e

private theorem up_rule (A) :
    (v.up h k A :ₒ v.shift (h-k) (v.red h A) ⟶ v.red k A) ∧
      v.up h k A ⊚ v.shiftArr (h-k) (v.reduce h A) =
        v.reduce k A ⊚ v.incoming (k-h) A := by
  have d : -(k-h) = h-k := neg_sub ..
  unfold up
  exact Classical.epsilon_spec (show ∃ f,
      (f :ₒ v.shift (h-k) (v.red h A) ⟶ v.red k A) ∧
      f ⊚ v.shiftArr (h-k) (v.reduce h A) =
        v.reduce k A ⊚ v.incoming (k-h) A from
    ⟨_, by wt, outOf_comp (by wt) (by wt) (v.up_ker ..)⟩)

theorem up_on (A) :
    v.up h k A :ₒ v.shift (h-k) (v.red h A) ⟶ v.red k A := (up_rule ..).1

@[simp, wt] theorem src_up (A) :
    (v.up h k A).src = v.shift (h-k) (v.red h A) := (up_on ..).src

@[simp, wt] theorem tgt_up (A) :
    (v.up h k A).tgt = v.red k A := (up_on ..).tgt

theorem up_reduce (A) :
    v.up h k A ⊚ v.shiftArr (h-k) (v.reduce h A) =
      v.reduce k A ⊚ v.incoming (k-h) A := (up_rule ..).2

@[simp] theorem up_self (A) : v.up h h A = (v.red h A).id := by
  have z := v.up_reduce h h A
  rwₒ [sub_self, shiftArr_zero, incoming_zero, comp_id] at z
  have m : h - h = 0 := sub_self _
  apply (v.epi_reduce h A).cancel (by wt) (by wt)
  rwₒ [z, id_comp]

theorem up_redArr (hf : f :ₒ A ⟶ B) :
    v.up h k B ⊚ v.shiftArr (h-k) (v.redArr h f) =
      v.redArr k f ⊚ v.up h k A := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A)).cancel (by wt) (by wt)
  rwₒ [comp_assoc, ← shiftArr_comp, v.redArr_reduce _ hf,
    shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]
  rw [← neg_sub k h, v.incoming_nat _ hf, ← comp_assoc,
    ← v.redArr_reduce _ hf, comp_assoc, neg_sub]
  rw [comp_assoc (v.redArr _ _) (v.up ..), up_reduce]

theorem up_mul (A B : W.C.Ob) :
    v.up h k (A * B) = v.up h k A * B.id := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by wt) ?_
  · rwₒ [up_reduce, reduce_mul, incoming_mul,
      reduce_mul, shiftArr_mul, ← comp_mul_comp, ← comp_mul_comp, up_reduce]
  · rw [tgt_shiftArr, tgt_reduce, red_mul, shift_mul]; wt

theorem mul_up (A B : W.C.Ob) :
    v.up h k (A * B) = A.id * v.up h k B := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by wt) ?_
  · rwₒ [up_reduce, mul_reduce, mul_incoming,
      mul_reduce, mul_shiftArr, ← comp_mul_comp, ← comp_mul_comp, up_reduce]
  · rw [tgt_shiftArr, tgt_reduce, mul_red, mul_shift]; wt

theorem down_shift (k h) (w : W.Place) (t) (A) :
    v.down k h (w.shift t A) = w.shiftArr t (v.down k h A) :=
  v.mul_down ..

theorem up_shift (w : W.Place) (t) (A) :
    v.up h k (w.shift t A) = w.shiftArr t (v.up h k A) :=
  v.mul_up ..

variable {h k}

theorem up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.up h k A ⊚ v.shiftArr (h-k) (v.down k h A) =
      v.incoming (k-h) (v.red k A) := by
  have d : -(k-h) = h-k := neg_sub ..
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce k A)).cancel (by wt) (by wt)
  rwₒ [comp_assoc, ← shiftArr_comp, v.down_reduce p le, up_reduce,
    ← v.incoming_nat (k-h) (v.reduce_on k A), d]

theorem im_up (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.up h k A).im = v.power (k-h) (v.red k A) := by
  rwₒ [power, ← v.up_down p le,
    (v.epi_shiftArr_of_epi _ (v.epi_down ..)).im_comp]

theorem exact_up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    Exact (v.up h k A) (v.down k (k-h) A) :=
  ⟨by wt, (v.im_up p le A).trans (v.ker_down ..).symm⟩

/-- Naturality for shortening by taking trace on initial interval. -/
theorem up_nat (p : 0 ≤ h) (le : h ≤ k)
    (hf : f :ₒ v.red k A ⟶ v.red k B) :
    v.up h k B ⊚ v.shiftArr (h-k) (v.redArr h f) =
      f ⊚ v.up h k A := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_down k h A)).cancel
  · rw [tgt_shiftArr, v.tgt_down p le, src_comp, src_shiftArr, src_redArr,
        hf.src, v.red_red_of_le p le]
  · wt
  · have m : (v.down k h A).tgt = (v.redArr h f).src := by
      rw [v.tgt_down p le, src_redArr, hf.src, v.red_red_of_le p le]
    rwₒ [comp_assoc, ← v.shiftArr_comp _ m, ← v.down_nat h hf,
      shiftArr_comp, ← comp_assoc, v.up_down p le,
      comp_assoc, v.up_down p le,
      ← v.incoming_nat _ hf, neg_sub]

@[wt] theorem mono_up (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    (v.up h k A).Mono := by
  have ti := v.tor_red p A
  have t : W.Tor (v.up h k A).src := by wt
  by_contra n
  have pos := W.charge_pos (ker_le_full _) (t.cut (ker_le_full _)) n
  have e := W.d_epi_eq (v.down_on (sub_nonneg.mpr le) (sub_le_self _ p) A) (v.epi_down ..)
  rw [← (v.exact_up_down p le A).eq, W.charge.im,
    v.d_red (p.trans le) a, v.d_red (sub_nonneg.mpr le) a] at e
  have f := W.charge.arr_add_ker (v.up h k A)
  rw [src_up, W.charge_obj, ti.d_shift, v.d_red p a] at f
  linarith only [e, f, pos]

theorem shortExact_up_down (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    ShortExact (v.up h k A) (v.down k (k-h) A) :=
  ⟨v.exact_up_down p le A, v.mono_up p le a, v.epi_down ..⟩

theorem up_up (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    v.up k l A ⊚ v.shiftArr (k-l) (v.up h k A) =
      v.up h l A := by
  have e : h-l = (k-l) + (h-k) := by ring
  apply (v.epi_shiftArr_of_epi (h-l) (v.epi_reduce h A)).cancel
  · rw [src_comp, src_shiftArr, src_up, tgt_shiftArr, tgt_reduce, e, shift_add]
  · wt
  · rw [v.up_reduce h l]
    rw [comp_assoc, e, shiftArr_add]
    rwₒ [← shiftArr_comp, up_reduce]
    rwₒ [shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]
    rw [← neg_sub l k, ← v.incoming_add (sub_nonneg.mpr le') (sub_nonneg.mpr le),
        sub_add_sub_cancel]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
