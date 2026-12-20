module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict

/-!
# Windows

For `l ≤ u`, `v.win l u A` is the cokernel of the transition
`v.step l u A` from the `l`-shift to the `u`-shift of `A`;
`winProj` the projection; `winArr` the window action on an arrow.
All can be written as reductions of duration `u-l` at the upper
endpoint. The choice is also literally the band for bundles.

For `l ≤ m ≤ u`, `winUp` (initial segment to whole) and `winDown`
(whole to final segment) give a sequence that's short exact for
bundles (right exact always).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

/- As elsewhere we use normal form throughout. -/
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (l u : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

theorem win_eq_red (A) :
    v.win l u A = v.red (u-l) (v.shift u A) :=
  (v.red_shift ..).symm

theorem winArr_eq_redArr (f) :
    v.winArr l u f = v.redArr (u-l) (v.shiftArr u f) :=
  (v.redArr_shiftArr ..).symm

theorem winProj_eq_reduce (A) :
    v.winProj l u A = v.reduce (u-l) (v.shift u A) :=
  (v.reduce_shift ..).symm

@[simp, wt] theorem src_winArr (f) :
    (v.winArr l u f).src = v.win l u f.src := by
  unfold winArr win
  wt

@[simp, wt] theorem tgt_winArr (f) :
    (v.winArr l u f).tgt = v.win l u f.tgt := by
  unfold winArr win
  wt

theorem winArr_on (s : f :ₒ A ⟶ B) :
    v.winArr l u f :ₒ v.win l u A ⟶ v.win l u B := by wt

@[simp, wt] theorem src_winProj (A) :
    (v.winProj l u A).src = v.shift u A := by
  unfold winProj; wt

@[simp, wt] theorem tgt_winProj (A) :
    (v.winProj l u A).tgt = v.win l u A := by
  unfold winProj win; wt

theorem winProj_on (A) :
    v.winProj l u A :ₒ v.shift u A ⟶ v.win l u A := by wt

@[wt] theorem epi_winProj (A) : (v.winProj l u A).Epi := by
  unfold winProj; wt

theorem exact_winProj (A) : Exact (v.step l u A) (v.winProj l u A) := by
  rw [step_eq_incoming, winProj_eq_reduce]
  exact v.exact_reduce ..

theorem ker_winProj (A) :
    (v.winProj l u A).ker = (v.step l u A).im :=
  (v.exact_winProj l u A).eq.symm

theorem winProj_eq_proj (A) :
    v.winProj l u A = (v.shift u A).proj (v.step l u A).im := by
  rw [winProj_eq_reduce, reduce_eq_proj, power, step_eq_incoming]

theorem win_eq_quot (A) :
    v.win l u A = (v.shift u A).quot (v.step l u A).im := by
  rw [← tgt_winProj, winProj_eq_proj, tgt_proj]

@[simp] theorem win_self (A) : v.win l l A = 0 := by simp [win]

variable {l u}

@[wt] theorem killed_win (p : l ≤ u) (A) : v.Killed (u-l) (v.win l u A) := by
  rw [win_eq_red]
  exact v.killed_red (sub_nonneg.mpr p) _

@[wt] theorem tor_win (p : l ≤ u) (A) : W.Tor (v.win l u A) :=
  (v.killed_win p A).tor

@[wt] theorem local_win (p : l ≤ u) (A) : v.Local (v.win l u A) :=
  (v.killed_win p A).isLocal

theorem d_win (p : l ≤ u) (a : W.Bundle A) :
    W.d (v.win l u A) = v.weight * (u-l) * W.r A := by
  rwₒ [win_eq_red, v.d_red (sub_nonneg.mpr p), r_shift]

theorem shortExact_winProj (p : l ≤ u) (a : W.Bundle A) :
    ShortExact (v.step l u A) (v.winProj l u A) :=
  ⟨v.exact_winProj .., by wt, by wt⟩

theorem winProj_eq_bandProj (p : l ≤ u) (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  rw [winProj_eq_proj, v.step_eq_incl p a, bandProj]

theorem win_eq_band (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by
  rw [win_eq_quot, v.step_eq_incl p a, band]

variable (l u)

/-! ## Functoriality -/

@[simp] theorem winArr_id (A : W.C.Ob) :
    v.winArr l u A.id = (v.win l u A).id := by
  rw [winArr, redArr_id, shiftArr_id, win]

theorem winArr_comp (e : f.tgt = g.src) :
    v.winArr l u (g ⊚ f) = v.winArr l u g ⊚ v.winArr l u f := by
  unfold winArr
  rwₒ [redArr_comp, shiftArr_comp]

@[wt] theorem iso_winArr (i : f.Iso) : (v.winArr l u f).Iso := by
  rw [winArr, iso_shiftArr]; wt

@[wt] theorem epi_winArr (i : f.Epi) : (v.winArr l u f).Epi := by
  unfold winArr; wt

theorem shortExact_winArr (h : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.winArr l u f) (v.winArr l u g) :=
  (v.shortExact_shiftArr u).mpr (v.shortExact_redArr _ h b)

theorem winArr_winProj (s : f :ₒ A ⟶ B) :
    v.winArr l u f ⊚ v.winProj l u A = v.winProj l u B ⊚ v.shiftArr u f := by
  rw [winArr_eq_redArr, winProj_eq_reduce, winProj_eq_reduce]
  exact v.redArr_reduce _ (by wt)

theorem win_plus (a : v.Live A) (b : v.Live B) :
    v.win l u (A ⊞ B) = v.win l u A ⊞ v.win l u B := by
  unfold win
  rwₒ [red_plus, shift_plus]

theorem winProj_plus (a : v.Live A) (b : v.Live B) :
    v.winProj l u (A ⊞ B) = v.winProj l u A ⊞ v.winProj l u B := by
  unfold winProj
  rwₒ [reduce_plus, shiftArr_plus]

theorem winArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.winArr l u (f ⊞ g) = v.winArr l u f ⊞ v.winArr l u g := by
  unfold winArr
  rwₒ [redArr_plus, shiftArr_plus]

theorem win_tag (A : W.C.Ob) (r) :
    v.win l u (A.tag r) = (v.win l u A).tag r := by
  unfold win
  rw [red_tag, shift_tag]

theorem winArr_enter (A : W.C.Ob) (r) :
    v.winArr l u (A.enter r) = (v.win l u A).enter r := by
  rw [winArr, redArr_enter, shiftArr_enter, win]

/-! ## Tensor and shifts -/

theorem win_mul (A B : W.C.Ob) :
    v.win l u (A * B) = v.win l u A * B := by
  rw [win, red_mul, shift_mul, win]

theorem mul_win (A B : W.C.Ob) :
    v.win l u (A * B) = A * v.win l u B := by
  rw [win, mul_red, mul_shift, win]

theorem winArr_mul (A B : W.C.Arr) :
    v.winArr l u (A * B) = v.winArr l u A * B := by
  rw [winArr, redArr_mul, shiftArr_mul, winArr]

theorem mul_winArr (A B : W.C.Arr) :
    v.winArr l u (A * B) = A * v.winArr l u B := by
  rw [winArr, mul_redArr, mul_shiftArr, winArr]

theorem winProj_mul (A B : W.C.Ob) :
    v.winProj l u (A * B) = v.winProj l u A * B.id := by
  rw [winProj, reduce_mul, shiftArr_mul, winProj]

theorem mul_winProj (A B : W.C.Ob) :
    v.winProj l u (A * B) = A.id * v.winProj l u B := by
  rw [winProj, mul_reduce, mul_shiftArr, winProj]

theorem win_shift (w : W.Place) (t) (A) :
    v.win l u (w.shift t A) = w.shift t (v.win l u A) :=
  v.mul_win ..

theorem shift_win (t) (A) :
    v.shift t (v.win l u A) = v.win (l+t) (u+t) A := by
  unfold win
  rw [← shift_add, add_sub_add_right_eq_sub, add_comm t]

theorem win_neg_zero (h) (A) :
    v.win (-h) 0 A = v.red h A := by
  simp [win]

variable {l u} in
theorem win_mul_win {l' u'} (e : u'-l' = u-l) (A B) :
    v.win l u A * v.win l' u' B = v.win (l+u') (u+u') (A * B) := by
  unfold win
  rw [add_sub_add_right_eq_sub, e, shift_mul_shift, red_mul_red]

theorem winArr_shiftArr (w : W.Place) (t) (A) :
    v.winArr l u (w.shiftArr t A) = w.shiftArr t (v.winArr l u A) :=
  v.mul_winArr ..

theorem shiftArr_winArr (t) (A) :
    v.shiftArr t (v.winArr l u A) = v.winArr (l+t) (u+t) A := by
  unfold winArr
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winArr_neg_zero (h) (A) :
    v.winArr (-h) 0 A = v.redArr h A := by
  simp [winArr]

variable {l u} in
theorem winArr_mul_winArr {l' u'} (e : u'-l' = u-l) (A B) :
    v.winArr l u A * v.winArr l' u' B = v.winArr (l+u') (u+u') (A * B) := by
  unfold winArr
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, redArr_mul_redArr]

theorem winProj_shift (w : W.Place) (t) (A) :
    v.winProj l u (w.shift t A) = w.shiftArr t (v.winProj l u A) :=
  v.mul_winProj ..

theorem shiftArr_winProj (t) (A) :
    v.shiftArr t (v.winProj l u A) = v.winProj (l+t) (u+t) A := by
  unfold winProj
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winProj_neg_zero (h) (A) :
    v.winProj (-h) 0 A = v.reduce h A := by
  simp [winProj]

variable {l u} in
theorem winProj_mul_winProj {l' u'} (e : u'-l' = u-l) (A B) :
    v.winProj l u A * v.winProj l' u' B = v.winProj (l+u') (u+u') (A * B) := by
  unfold winProj
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, reduce_mul_reduce]

/-! ## Subdivision -/

-- variables rendered in window order
section
variable (i j k : ℝ)

theorem winDown_eq_down (A) :
    v.winDown i j k A = v.down (k-i) (k-j) (v.shift k A) :=
  (v.down_shift ..).symm

theorem winDown_eq_reduce (A) :
    v.winDown i j k A = v.reduce (k-j) (v.win i k A) := by
  rw [winDown_eq_down, down, win_eq_red]

theorem winUp_eq_up (A) :
    v.winUp i j k A = v.up (j-i) (k-i) (v.shift k A) :=
  (v.up_shift ..).symm

@[simp, wt] theorem src_winDown (A) :
    (v.winDown i j k A).src = v.win i k A := by
  rw [winDown_eq_reduce, src_reduce]

@[wt] theorem epi_winDown (A) :
    (v.winDown i j k A).Epi := by rw [winDown_eq_reduce]; wt

theorem ker_winDown (A) :
    (v.winDown i j k A).ker = v.power (k-j) (v.win i k A) := by
  rw [winDown_eq_reduce, ker_reduce]

@[simp, wt] theorem tgt_winUp (A) :
    (v.winUp i j k A).tgt = v.win i k A := by
  rw [winUp_eq_up, tgt_up, win_eq_red]

@[simp, wt] theorem src_winUp (A) :
    (v.winUp i j k A).src = v.win i j A := by
  rw [winUp, src_shiftArr, src_up, ← shift_add,
    show k + (j-i-(k-i)) = j by ring, win]

theorem winUp_on (A) :
    v.winUp i j k A :ₒ v.win i j A ⟶ v.win i k A := by wt

theorem winUp_winProj (A) :
    v.winUp i j k A ⊚ v.winProj i j A =
      v.winProj i k A ⊚ v.step j k A := by
  have e := v.up_reduce (j-i) (k-i) (v.shift k A)
  rw [reduce_shift, ← shiftArr_add, show j-i-(k-i)+k = j by ring,
      show k-i-(j-i) = k-j by ring] at e
  rw [winUp_eq_up, winProj, e, winProj_eq_reduce, step_eq_incoming]

@[simp] theorem winUp_self (A) :
    v.winUp i k k A = (v.win i k A).id := by
  rw [winUp_eq_up, up_self, win_eq_red]

@[simp] theorem winDown_self (A) :
    v.winDown i i k A = (v.win i k A).id := by
  rw [winDown_eq_down, down_self, win_eq_red]

theorem winUp_mul (A B : W.C.Ob) :
    v.winUp i j k (A * B) = v.winUp i j k A * B.id := by
  rw [winUp, up_mul, shiftArr_mul, winUp]

theorem mul_winUp (A B : W.C.Ob) :
    v.winUp i j k (A * B) = A.id * v.winUp i j k B := by
  rw [winUp, mul_up, mul_shiftArr, winUp]

theorem winUp_shift (w : W.Place) (t) (A) :
    v.winUp i j k (w.shift t A) = w.shiftArr t (v.winUp i j k A) :=
  v.mul_winUp ..

theorem shiftArr_winUp (t) (A) :
    v.shiftArr t (v.winUp i j k A) = v.winUp (i+t) (j+t) (k+t) A := by
  unfold winUp
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winDown_mul (A B : W.C.Ob) :
    v.winDown i j k (A * B) = v.winDown i j k A * B.id := by
  rw [winDown, down_mul, shiftArr_mul, winDown]

theorem mul_winDown (A B : W.C.Ob) :
    v.winDown i j k (A * B) = A.id * v.winDown i j k B := by
  rw [winDown, mul_down, mul_shiftArr, winDown]

theorem winDown_shift (w : W.Place) (t) (A) :
    v.winDown i j k (w.shift t A) = w.shiftArr t (v.winDown i j k A) :=
  v.mul_winDown ..

theorem shiftArr_winDown (t) (A) :
    v.shiftArr t (v.winDown i j k A) = v.winDown (i+t) (j+t) (k+t) A := by
  unfold winDown
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winUp_winArr (s : f :ₒ A ⟶ B) :
    v.winUp i j k B ⊚ v.winArr i j f =
      v.winArr i k f ⊚ v.winUp i j k A := by
  apply (v.epi_winProj i j A).cancel (by wt) (by wt)
  rw [comp_assoc, v.winArr_winProj _ _ s, ← comp_assoc,
    winUp_winProj, comp_assoc, v.step_nat _ _ s]
  rw [comp_assoc (v.winArr ..), winUp_winProj,
      ← comp_assoc (v.winArr ..), v.winArr_winProj _ _ s, comp_assoc]

variable {i j k}

@[wt] theorem tgt_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winDown i j k A).tgt = v.win j k A := by
  rw [winDown_eq_down, win_eq_red]
  exact v.tgt_down (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_on (p : i ≤ j) (q : j ≤ k) (A) :
    v.winDown i j k A :ₒ v.win i k A ⟶ v.win j k A := by wt

theorem winDown_winProj (p : i ≤ j) (q : j ≤ k) (A) :
    v.winDown i j k A ⊚ v.winProj i k A = v.winProj j k A := by
  rw [winDown_eq_down, winProj_eq_reduce, winProj_eq_reduce]
  exact v.down_reduce (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_winArr (p : i ≤ j) (q : j ≤ k) (s : f :ₒ A ⟶ B) :
    v.winDown i j k B ⊚ v.winArr i k f =
      v.winArr j k f ⊚ v.winDown i j k A := by
  simp only [winDown_eq_down, winArr_eq_redArr]
  exact v.down_redArr (sub_nonneg.mpr q) (sub_le_sub_left p k) (by wt)

theorem im_winUp (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winUp i j k A).im = v.power (k-j) (v.win i k A) := by
  rw [winUp_eq_up, win_eq_red, v.im_up (sub_nonneg.mpr p) (sub_le_sub_right q i),
    show k-i-(j-i) = k-j by ring]

theorem exact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    Exact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨by wt, (v.im_winUp p q A).trans (v.ker_winDown ..).symm⟩

@[wt] theorem mono_winUp (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    (v.winUp i j k A).Mono := by
  rw [winUp_eq_up]
  exact v.mono_up (sub_nonneg.mpr p) (sub_le_sub_right q i) (by wt)

theorem shortExact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    ShortExact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨v.exact_winUp_winDown p q A, by wt, by wt⟩

variable {l}

theorem winDown_winDown (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    v.winDown j k l A ⊚ v.winDown i j l A = v.winDown i k l A := by
  apply (v.epi_winProj i l A).cancel (by wt) (by wt)
  rw [comp_assoc, v.winDown_winProj p (q.trans r), v.winDown_winProj q r,
    v.winDown_winProj (p.trans q) r]

theorem winUp_winUp (p : j ≤ k) (q : k ≤ l) (A) :
    v.winUp i k l A ⊚ v.winUp i j k A = v.winUp i j l A := by
  apply (v.epi_winProj i j A).cancel (by wt) (by wt)
  rw [comp_assoc, winUp_winProj, ← comp_assoc, winUp_winProj,
      winUp_winProj, comp_assoc, v.step_comp p q]

theorem winDown_winUp (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    v.winDown i j l A ⊚ v.winUp i k l A =
      v.winUp j k l A ⊚ v.winDown i j k A := by
  apply (v.epi_winProj i k A).cancel (by wt) (by wt)
  rw [comp_assoc, winUp_winProj, ← comp_assoc, v.winDown_winProj p (q.trans r),
      comp_assoc, v.winDown_winProj p q, winUp_winProj]

end

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
