module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Step

/-!
# Objects supported at a place

`v.power h A` is also `v.power h 1 * A.full`. The scalar makes the
behavior on images and under tensor operations transparent.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob Cut

-- All API here is for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr} {U : W.C.Cut}

/-! ## The power ideal -/

@[wt] theorem power_le (A) : v.power h A ≤ A.full := by unfold power; wt

@[simp] theorem power_zero (A) : v.power 0 A = A.full := by
  rw [power, incoming_zero, im_id]

theorem power_of_neg {h} (p : h < 0) (A) : v.power h A = ⊥ := by
  rw [power, v.incoming_of_neg p, im_zero]

theorem power_mul (A B : W.C.Ob) : v.power h (A * B) = v.power h A * B.full := by
  rw [power, incoming_mul, im_mul, im_id, power]

theorem mul_power (A B : W.C.Ob) : v.power h (A * B) = A.full * v.power h B := by
  rw [power, mul_incoming, im_mul, im_id, power]

theorem power_one_mul (A : W.C.Ob) : v.power h 1 * A.full = v.power h A := by
  rw [← power_mul, one_mul]

theorem power_one_mul_le (U) : v.power h 1 * U ≤ U :=
  calc
    _ ≤ 1 * U := mul_le_mul_left ((v.power_le h 1).trans_eq full_one) _
    _ = _ := one_mul _

theorem map_power_one_mul (u : U ≤ f.src.full) :
    f.map (v.power h 1 * U) = v.power h 1 * f.map U := by
  simpa only [id_one, one_mul] using map_id_mul (v.power_le h 1) u

theorem map_power (s : f.src = A) :
    f.map (v.power h A) = v.power h 1 * f.im := by
  rwₒ [← power_one_mul, map_power_one_mul, map_full]

theorem map_power_le (hf : f :ₒ A ⟶ B) :
    f.map (v.power h A) ≤ v.power h B := by
  rw [v.map_power _ hf.src, ← v.power_one_mul h B]
  exact mul_le_mul_right (by wt) _

theorem map_power_of_epi (hf : f :ₒ A ⟶ B) (e : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [v.map_power _ hf.src, e.im, hf.tgt, power_one_mul]

theorem map_incoming_shift (u : U ≤ A.full) :
    (v.incoming h A).map (v.shiftCut (-h) U) = v.power h 1 * U := by
  rw [power, incoming_one, incoming, shiftCut]
  rwₒ [map_mul_id, map_full]

theorem power_add {h} (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.power (h+k) A = v.power h 1 * v.power k A := by
  rw [power, v.incoming_add p q, im_comp, ← shiftCut_im]
  exact v.map_incoming_shift _ (v.power_le ..)

theorem power_anti {h k} (p : 0 ≤ h) (e : h ≤ k) (A) :
    v.power k A ≤ v.power h A := by
  rw [← sub_add_cancel k h, v.power_add (sub_nonneg.mpr e) p]
  exact v.power_one_mul_le ..

theorem eta_power {h} (p : 0 ≤ h) (A) :
    W.η.cut (v.power h A) = (W.η.ob A).full := by
  rw [power, W.η.cut_imT, v.eta_incoming p, im_id]

theorem power_shift (w : W.Place) (t) (A) :
    v.power h (w.shift t A) = w.shiftCut t (v.power h A) :=
  v.mul_power h _ _

/-! ## Killed and Local -/

variable {h}

theorem killed_iff (p : 0 ≤ h) : v.Killed h A ↔ v.power h A = ⊥ :=
  ⟨fun e => e.power, fun e => ⟨p,e⟩⟩

theorem killed_iff_incoming (p : 0 ≤ h) :
    v.Killed h A ↔ v.incoming h A = (v.shift (-h) A).zero A := by
  rw [v.killed_iff p, power, eq_zero_iff_im (v.incoming_on ..)]

theorem killed_iff_outgoing (p : 0 ≤ h) :
    v.Killed h A ↔ v.outgoing h A = A.zero (v.shift h A) := by
  rw [v.killed_iff_incoming p, ← v.shiftArr_inj h,
    ← outgoing_eq_shiftArr, shiftArr_zero_arr, shift_shift_neg]

@[wt] theorem killed_zero (p : 0 ≤ h) : v.Killed h 0 :=
  ⟨p, le_bot_iff.mp ((v.power_le ..).trans_eq full_zero)⟩

@[simp] theorem killed_zero_iff : v.Killed 0 A ↔ A = 0 := by
  rw [v.killed_iff le_rfl, power_zero]
  exact ⟨StrictZero.eq_zero A, fun e => by rw [e, full_zero]⟩

namespace Killed
variable {v}

theorem incoming (a : v.Killed h A) :
    v.incoming h A = (v.shift (-h) A).zero A :=
  (v.killed_iff_incoming a.nonneg).mp a

theorem outgoing (a : v.Killed h A) :
    v.outgoing h A = A.zero (v.shift h A) :=
  (v.killed_iff_outgoing a.nonneg).mp a

theorem tor (a : v.Killed h A) : W.Tor A := by
  rw [W.tor_iff, ← v.eta_power a.nonneg, a.power, W.η.cut_bot]

theorem isLocal (a : v.Killed h A) : v.Local A := ⟨_, a⟩

theorem of_le (a : v.Killed h A) {k} (e : h ≤ k) : v.Killed k A :=
  ⟨a.nonneg.trans e, le_bot_iff.mp ((v.power_anti a.nonneg e A).trans_eq a.power)⟩

theorem map_power (b : v.Killed h B) (hf : f :ₒ A ⟶ B) :
    f.map (v.power h A) = ⊥ :=
  le_bot_iff.mp ((v.map_power_le _ hf).trans_eq b.power)

theorem le_ker (b : v.Killed h B) (hf : f :ₒ A ⟶ B) :
    v.power h A ≤ f.ker := by
  rwₒ [← map_eq_bot_iff, b.map_power hf]

theorem of_mono (b : v.Killed h B) (hf : f :ₒ A ⟶ B) (m : f.Mono) : v.Killed h A :=
  ⟨b.nonneg, le_bot_iff.mp ((b.le_ker hf).trans_eq m.ker)⟩

theorem of_epi (a : v.Killed h A) (hf : f :ₒ A ⟶ B) (e : f.Epi) : v.Killed h B := by
  refine ⟨a.nonneg, ?_⟩
  rw [← v.map_power_of_epi _ hf e, a.power, map_bot]

@[wt] theorem sub (a : v.Killed h A) (U) : v.Killed h (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

@[wt] theorem quot (a : v.Killed h A) (U) : v.Killed h (A.quot U) :=
  a.of_epi (proj_on ..) (epi_proj ..)

@[wt] theorem tag (a : v.Killed h A) (r) : v.Killed h (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

@[wt] theorem mul_right (a : v.Killed h A) (B) : v.Killed h (A * B) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_mul, a.power, bot_mul_cut]

@[wt] theorem mul_left (a : v.Killed h A) (B) : v.Killed h (B * A) := by
  refine ⟨a.nonneg, ?_⟩
  rw [mul_power, a.power, mul_bot_cut]

@[wt] theorem shift (a : v.Killed h A) (w : W.Place) (t) :
    v.Killed h (w.shift t A) :=
  a.mul_left _

theorem power_one_mul_eq (a : v.Killed h A) (u : U ≤ A.full) :
    v.power h 1 * U = ⊥ := by
  exact le_bot_iff.mp ((mul_le_mul_right u _).trans_eq
    ((v.power_one_mul h A).trans a.power))

end Killed

theorem power_plus (h) (A B : W.C.Ob) :
    v.power h (A ⊞ B) = A.box B (v.power h A) (v.power h B) := by
  rw [box, map_power _ _ (src_inl ..), map_power _ _ (src_inr ..),
      ← mul_sup_cut, sup_im_inl_inr, power_one_mul]

variable {v} in
@[wt] theorem Killed.plus (a : v.Killed h A) (b : v.Killed h B) :
    v.Killed h (A ⊞ B) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_plus, a.power, b.power, box, map_bot, map_bot, sup_bot_eq]

@[simp] theorem killed_plus :
    v.Killed h (A ⊞ B) ↔ v.Killed h A ∧ v.Killed h B :=
  ⟨fun a => ⟨a.of_mono (by wt) (mono_inl A B), a.of_mono (by wt) (mono_inr A B)⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem killed_shift (w : W.Place) (t) :
    v.Killed h (w.shift t A) ↔ v.Killed h A :=
  ⟨fun a => by simpa only [shift_neg_shift] using a.shift w (-t),
    fun a => a.shift w t⟩

theorem killed_exact (ex : Exact f g)
    (a : v.Killed h f.src) {k} (b : v.Killed k g.tgt) :
    v.Killed (h+k) f.tgt := by
  refine ⟨add_nonneg a.nonneg b.nonneg, ?_⟩
  have le : v.power k f.tgt ≤ f.im := ex.eq.symm ▸ b.le_ker ⟨ex.mid.symm, rfl⟩
  rw [v.power_add a.nonneg b.nonneg]
  apply le_bot_iff.mp
  refine le_trans (mul_le_mul_right le _) ?_
  rw [← v.map_power h (f := f) rfl, a.power, map_bot]

theorem killed_quot_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.quot U) ↔ v.power h A ≤ U := by
  rwₒ [v.killed_iff p, ← v.map_power_of_epi h (A.proj_on U) (A.epi_proj U),
    map_eq_bot_iff, ker_proj u]

theorem killed_sub_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.sub U) ↔ v.power h 1 * U = ⊥ := by
  rwₒ [v.killed_iff p, ← (A.mono_incl U).map_inj, map_bot, map_power,
    im_incl u]

namespace Local
variable {v}

theorem tor (a : v.Local A) : W.Tor A := a.elim fun _ h => h.tor

theorem of_mono (b : v.Local B) (hf : f :ₒ A ⟶ B) (m : f.Mono) :
    v.Local A := b.elim fun _ h => (h.of_mono hf m).isLocal

theorem of_epi (a : v.Local A) (hf : f :ₒ A ⟶ B) (e : f.Epi) :
    v.Local B := a.elim fun _ h => (h.of_epi hf e).isLocal

@[wt] theorem sub (a : v.Local A) (U) : v.Local (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

@[wt] theorem quot (a : v.Local A) (U) : v.Local (A.quot U) :=
  a.of_epi (proj_on ..) (epi_proj ..)

@[wt] theorem tag (a : v.Local A) (r) : v.Local (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

@[wt] theorem mul_right (a : v.Local A) (B) : v.Local (A * B) :=
  a.elim fun _ h => (h.mul_right B).isLocal

@[wt] theorem mul_left (a : v.Local A) (B) : v.Local (B * A) :=
  a.elim fun _ h => (h.mul_left B).isLocal

@[wt] theorem shift (a : v.Local A) (w : W.Place) (t) :
    v.Local (w.shift t A) :=
  a.mul_left _

theorem common (a : v.Local A) (b : v.Local B) :
    ∃ h, v.Killed h A ∧ v.Killed h B := by
  obtain ⟨h,a⟩ := a
  obtain ⟨k,b⟩ := b
  exact ⟨_, a.of_le (le_max_left h k), b.of_le (le_max_right ..)⟩

@[wt] theorem plus (a : v.Local A) (b : v.Local B) : v.Local (A ⊞ B) := by
  obtain ⟨_, a, b⟩ := a.common b
  exact (a.plus b).isLocal

end Local

@[simp, wt] theorem local_zero : v.Local 0 := (v.killed_zero (le_refl 0)).isLocal

@[simp] theorem local_plus :
    v.Local (A ⊞ B) ↔ v.Local A ∧ v.Local B :=
  ⟨fun a => ⟨a.of_mono (by wt) (mono_inl A B), a.of_mono (by wt) (mono_inr A B)⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem local_shift (w : W.Place) (t) :
    v.Local (w.shift t A) ↔ v.Local A := by
  simp only [Local, killed_shift]

theorem local_exact (ex : Exact f g)
    (a : v.Local f.src) (b : v.Local g.tgt) : v.Local f.tgt := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  exact (v.killed_exact ex a b).isLocal

theorem local_shortExact (ex : ShortExact f g) :
    v.Local f.tgt ↔ v.Local f.src ∧ v.Local g.tgt :=
  ⟨fun h => ⟨h.of_mono (by wt) ex.mono, h.of_epi ⟨ex.mid.symm,rfl⟩ ex.epi⟩,
    fun p => v.local_exact ex.toExact p.1 p.2⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
