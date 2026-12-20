module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat

/-!
# The reduction functor

`v.red h` on objects and `v.redArr h` on arrows are simply tensoring
by the tape on the left. `v.reduce h` is the canonical quotient map.

Reduction is exact on SES ending in a bundle (`shortExact_redArr`),
strict with tensor (`red_mul_red`, `redArr_mul_redArr`), central,
idempotent; nested reductions combine at the minimum duration.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

-- All API here is for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

/-! ## Functoriality and exactness -/

@[simp, wt] theorem src_redArr (f) : (v.redArr h f).src = v.red h f.src :=
  src_mul ..

@[simp, wt] theorem tgt_redArr (f) : (v.redArr h f).tgt = v.red h f.tgt :=
  tgt_mul ..

theorem redArr_on (hf : f :ₒ A ⟶ B) :
    v.redArr h f :ₒ v.red h A ⟶ v.red h B := by wt

@[simp] theorem redArr_id (A : W.C.Ob) :
    v.redArr h A.id = (v.red h A).id :=
  (id_mul ..).symm

@[simp] theorem redArr_zero_arr (A B : W.C.Ob) :
    v.redArr h (A.zero B) = (v.red h A).zero (v.red h B) :=
  mul_zero_arr ..

theorem redArr_add (e : f.Par g) :
    v.redArr h (f + g) = v.redArr h f + v.redArr h g :=
  mul_add_arr _ e

@[simp] theorem redArr_neg (f) :
    v.redArr h (-f) = -v.redArr h f :=
  mul_neg_arr ..

theorem redArr_sub (e : f.Par g) :
    v.redArr h (f - g) = v.redArr h f - v.redArr h g :=
  mul_sub_arr _ e

theorem redArr_comp (mid : f.tgt = g.src) :
    v.redArr h (g ⊚ f) = v.redArr h g ⊚ v.redArr h f :=
  id_mul_comp _ mid

theorem redArr_of_neg {h} (n : h < 0) (f) :
    v.redArr h f = f := by
  rw [redArr, v.tape_of_neg n, id_one, one_mul]

@[wt] theorem iso_redArr (i : f.Iso) : (v.redArr h f).Iso :=
  (iso_id _).mul i

@[wt] theorem epi_redArr (e : f.Epi) : (v.redArr h f).Epi :=
  e.id_mul _

theorem exact_redArr (ex : Exact f g) (e : g.Epi) :
    Exact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_epi e _

theorem shortExact_redArr (ex : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_flat_tgt b.flat _

/-! ## Naturality -/

theorem redArr_reduce (hf : f :ₒ A ⟶ B) :
    v.redArr h f ⊚ v.reduce h A = v.reduce h B ⊚ f := by
  rwₒ [redArr, reduce, reduce, ← comp_mul_comp, id_comp, comp_id,
    mul_eq_comp (v.tapeProj h) f, src_tapeProj, id_one, one_mul, hf.tgt]

theorem redArr_eq_of_reduce (hf : f :ₒ A ⟶ B)
    (s : g.src = v.red h A)
    (e : g ⊚ v.reduce h A = v.reduce h B ⊚ f) :
    v.redArr h f = g := by
  apply (v.epi_reduce h A).cancel (by wt) (by wt)
  rw [v.redArr_reduce h hf, e]

theorem map_redArr_reduce (hf : f :ₒ A ⟶ B) (U) :
    (v.redArr h f).map ((v.reduce h A).map U) = (v.reduce h B).map (f.map U) := by
  rw [← map_comp, v.redArr_reduce h hf, map_comp]

theorem map_reduce {U} (u : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by
  calc
    _ = (v.tapeProj h * A.id).map ((1 : W.C.Ob).full * U) := by
      rw [reduce, full_one, one_mul]
    _ = _ := by
      rwₒ [map_mul_id _ u, map_full, (v.epi_tapeProj h).im, tgt_tapeProj]

theorem im_redArr (t : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by
  rwₒ [map_reduce, redArr, im_mul, im_id]

namespace Killed
variable {v h}

theorem redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : f :ₒ A ⟶ B) :
    v.redArr h f = f := by
  apply v.redArr_eq_of_reduce h hf (hf.src.trans a.red_eq.symm)
  rwₒ [a.reduce_eq, b.reduce_eq, comp_id, id_comp]

/-- If the target is killed, redArr already gives the descended map. -/
theorem redArr_reduce (b : v.Killed h B) (hf : f :ₒ A ⟶ B) :
    v.redArr h f ⊚ v.reduce h A = f := by
  rw [v.redArr_reduce h hf, b.reduce_eq, id_comp hf.tgt]

theorem tape_mul (a : v.Killed h A) {U} (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← v.map_reduce _ u, a.reduce_eq, map_id, inf_of_le_left u]

end Killed

/-! ## Compatibility with tensoring by any factor -/

theorem red_mul (A B : W.C.Ob) :
    v.red h (A * B) = v.red h A * B :=
  (mul_assoc ..).symm

theorem redArr_mul (f g : W.C.Arr) :
    v.redArr h (f * g) = v.redArr h f * g :=
  (mul_assoc ..).symm

theorem reduce_mul (A B : W.C.Ob) :
    v.reduce h (A * B) = v.reduce h A * B.id := by
  rw [reduce, id_mul, ← mul_assoc]
  rfl

theorem red_eq_right (A) :
    v.red h A = A * v.tape h :=
  (v.central_tape h).mul_comm _

theorem redArr_eq_right (f) :
    v.redArr h f = f * (v.tape h).id :=
  (v.central_tape h).id_comm _

theorem reduce_eq_right (A) :
    v.reduce h A = A.id * v.tapeProj h :=
  (v.tapeProj_on h).mul_comm central_one (v.central_tape h) _

theorem mul_red (A B : W.C.Ob) :
    v.red h (A * B) = A * v.red h B := by
  rw [red_eq_right, red_eq_right, mul_assoc]

theorem mul_redArr (f g : W.C.Arr) :
    v.redArr h (f * g) = f * v.redArr h g := by
  rw [redArr_eq_right, redArr_eq_right, mul_assoc]

theorem mul_reduce (A B : W.C.Ob) :
    v.reduce h (A * B) = A.id * v.reduce h B := by
  rw [reduce_eq_right, reduce_eq_right, id_mul, mul_assoc]

theorem swap_red_left (A B) :
    (v.red h A).swap B = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_left ..

theorem swap_red_right (A B : W.C.Ob) :
    A.swap (v.red h B) = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_right ..

/-! ## Shifts -/

theorem red_shift (w : W.Place) (t) (A) :
    v.red h (w.shift t A) = w.shift t (v.red h A) :=
  v.mul_red h _ _

theorem redArr_shiftArr (w : W.Place) (t) (f) :
    v.redArr h (w.shiftArr t f) = w.shiftArr t (v.redArr h f) :=
  v.mul_redArr h _ _

theorem reduce_shift (w : W.Place) (t) (A) :
    v.reduce h (w.shift t A) = w.shiftArr t (v.reduce h A) :=
  v.mul_reduce h _ _

theorem redArr_step (w : W.Place) (s t) (A) :
    v.redArr h (w.step s t A) = w.step s t (v.red h A) := by
  rw [step, mul_redArr, redArr_id, step]

theorem redArr_incoming (w : W.Place) (t) (A) :
    v.redArr h (w.incoming t A) = w.incoming t (v.red h A) := by
  rw [incoming_eq, redArr_step, incoming_eq]

theorem redArr_outgoing (w : W.Place) (t) (A) :
    v.redArr h (w.outgoing t A) = w.outgoing t (v.red h A) := by
  rw [outgoing_eq, redArr_step, outgoing_eq]

/-! ## Commutation of reductions -/

theorem red_comm (w : W.Place) (k) (A) :
    v.red h (w.red k A) = w.red k (v.red h A) :=
  v.mul_red h _ _

theorem redArr_comm (w : W.Place) (k) (f) :
    v.redArr h (w.redArr k f) = w.redArr k (v.redArr h f) :=
  v.mul_redArr h _ _

theorem redArr_on_reduce (w : W.Place) (k) (A) :
    v.redArr h (w.reduce k A) = w.reduce k (v.red h A) := by
  rw [reduce, mul_redArr, redArr_id, reduce]

theorem reduce_comm (w : W.Place) (k) (A) :
    v.reduce h (w.red k A) ⊚ w.reduce k A = w.reduce k (v.red h A) ⊚ v.reduce h A := by
  rw [← redArr_on_reduce, w.redArr_reduce k (v.reduce_on h A)]

/-! ## Same-place collapse -/

theorem red_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.red k (v.red h A) = v.red h A :=
  ((v.killed_red p A).of_le le).red_eq

theorem red_red_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    v.red k (v.red h A) = v.red k A := by
  rw [red_comm, v.red_red_of_ge p le]

theorem red_red {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    v.red h (v.red k A) = v.red (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.red_red_of_le p r]
  · rw [min_eq_right r, v.red_red_of_ge q r]

theorem redArr_redArr_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr h f :=
  ((v.killed_red p f.src).of_le le).redArr_eq
    ((v.killed_red p f.tgt).of_le le) (by wt)

theorem redArr_redArr_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (f) :
    v.redArr k (v.redArr h f) = v.redArr k f := by
  rw [redArr_comm, v.redArr_redArr_of_ge p le]

theorem redArr_redArr {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f) :
    v.redArr h (v.redArr k f) = v.redArr (min h k) f := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.redArr_redArr_of_le p r]
  · rw [min_eq_right r, v.redArr_redArr_of_ge q r]

theorem reduce_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.reduce k (v.red h A) = (v.red h A).id :=
  ((v.killed_red p A).of_le le).reduce_eq

theorem reduce_reduce_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.reduce k (v.red h A) ⊚ v.reduce h A = v.reduce h A := by
  rwₒ [v.reduce_red_of_ge p le, id_comp]

theorem reduce_reduce_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    v.reduce k (v.red h A) ⊚ v.reduce h A = v.reduce k A := by
  rw [reduce_comm, v.reduce_reduce_of_ge p le]

theorem reduce_reduce {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    v.reduce h (v.red k A) ⊚ v.reduce k A = v.reduce (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.reduce_reduce_of_le p r]
  · rw [min_eq_right r, v.reduce_reduce_of_ge q r]

@[simp, wt] theorem red_red_self (A) : v.red h (v.red h A) = v.red h A := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.red_of_neg n]
  · exact v.red_red_of_le p le_rfl A

@[simp] theorem redArr_redArr_self (f) : v.redArr h (v.redArr h f) = v.redArr h f := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n]
  · exact v.redArr_redArr_of_le p le_rfl f

@[simp] theorem reduce_red_self (A) :
    v.reduce h (v.red h A) = (v.red h A).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n]
  · exact v.reduce_red_of_ge p le_rfl A

/-! ## Products of reductions -/

theorem red_mul_red (A B) :
    v.red h A * v.red h B = v.red h (A * B) := by
  rw [← red_mul, ← mul_red, red_red_self]

theorem redArr_mul_redArr (f g) :
    v.redArr h f * v.redArr h g = v.redArr h (f * g) := by
  rw [← redArr_mul, ← mul_redArr, redArr_redArr_self]

theorem reduce_mul_reduce (A B) :
    v.reduce h A * v.reduce h B = v.reduce h (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, reduce_red_self, id_comp (tgt_reduce ..)]

theorem redArr_swap (A B : W.C.Ob) :
    v.redArr h (A.swap B) = (v.red h A).swap (v.red h B) := by
  rw [swap_red_left, swap_red_right, redArr_redArr_self]

theorem red_mul_red_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.red h A * v.red k B = v.red (min h k) (A * B) := by
  rw [← red_mul, ← mul_red, v.red_red p q]

theorem redArr_mul_redArr_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f g) :
    v.redArr h f * v.redArr k g = v.redArr (min h k) (f * g) := by
  rw [← redArr_mul, ← mul_redArr, v.redArr_redArr p q]

theorem reduce_mul_reduce_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.reduce h A * v.reduce k B = v.reduce (min h k) (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, v.reduce_reduce p q]

namespace Killed
variable {v h}

theorem red_mul_eq (a : v.Killed h A) (B) : v.red h B * A = B * A := by
  rw [← red_mul, mul_red, a.red_eq]

theorem mul_red_eq (a : v.Killed h A) (B) : A * v.red h B = A * B := by
  rw [← mul_red, red_mul, a.red_eq]

theorem redArr_mul_eq (a : v.Killed h A) (b : v.Killed h B) (hf : f :ₒ A ⟶ B) (g) :
    v.redArr h g * f = g * f := by
  rw [← redArr_mul, mul_redArr, a.redArr_eq b hf]

theorem mul_redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : f :ₒ A ⟶ B) (g) :
    f * v.redArr h g = f * g := by
  rw [← mul_redArr, redArr_mul, a.redArr_eq b hf]

theorem reduce_mul_id (a : v.Killed h A) (B) :
    v.reduce h B * A.id = (B * A).id := by
  rw [← reduce_mul, (a.mul_left _).reduce_eq]

theorem id_mul_reduce (a : v.Killed h A) (B) :
    A.id * v.reduce h B = (A * B).id := by
  rw [← mul_reduce, (a.mul_right _).reduce_eq]

theorem reduce_mul_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    v.reduce h B * f = B.id * f := by
  rwₒ [mul_eq_comp, t, a.reduce_mul_id, src_reduce, id_comp]

theorem mul_reduce_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    f * v.reduce h B = f * B.id := by
  rwₒ [mul_eq_comp', t, a.id_mul_reduce, src_reduce, id_comp]

end Killed

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
