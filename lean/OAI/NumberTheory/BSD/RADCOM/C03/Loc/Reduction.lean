module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Force

/-!
# Reduction as tensor and strict quotient

`v.red h A` is the reduction in duration h (use with `0 ≤ h`).
It is defined as `v.tape h * A`, and the reduction map `v.reduce h A`
as `v.tapeProj h * A.id`. Using roofs we also identify the reduction
with the chosen quotient of `A` by `v.power h A`. In particular
reduction is the strict identity when already killed by h.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

-- All API here is for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

/-! ## The tape and its quotient map -/

theorem tape_eq :
    v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  rw [power, incoming_one]; rfl

theorem tapeProj_eq :
    v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  rw [power, incoming_one]; rfl

theorem tapeProj_on : v.tapeProj h :ₒ 1 ⟶ v.tape h := proj_on ..

@[simp, wt] theorem src_tapeProj : (v.tapeProj h).src = 1 := (tapeProj_on ..).src
@[simp, wt] theorem tgt_tapeProj : (v.tapeProj h).tgt = v.tape h := (tapeProj_on ..).tgt

@[wt] theorem epi_tapeProj : (v.tapeProj h).Epi := epi_proj ..

theorem ker_tapeProj : (v.tapeProj h).ker = v.power h 1 := by
  rwₒ [tapeProj_eq, ker_proj]

theorem exact_tapeProj : Exact (v.incoming h 1) (v.tapeProj h) :=
  ⟨by wt, (ker_tapeProj ..).symm⟩

@[wt] theorem killed_tape {h} (p : 0 ≤ h) : v.Killed h (v.tape h) := by
  rw [tape_eq]
  exact (v.killed_quot_iff p (by wt)).mpr le_rfl

@[wt] theorem tor_tape {h} (p : 0 ≤ h) : W.Tor (v.tape h) :=
  (v.killed_tape p).tor

@[simp, wt] theorem tape_zero : v.tape 0 = 0 := by
  rw [tape_eq, power_zero, quot_full]

-- Off-range bookkeeping. Using the conventions for non-integral
-- inclusions this is the unit.
theorem tape_of_neg {h} (n : h < 0) : v.tape h = 1 := by
  rw [tape_eq, v.power_of_neg n, quot_bot]

theorem tapeProj_of_neg {h} (n : h < 0) : v.tapeProj h = 1 := by
  rw [tapeProj_eq, v.power_of_neg n, proj_bot, id_one]

/-! ## The reduction quotient -/

@[simp, wt] theorem src_reduce (A) : (v.reduce h A).src = A := by
  rw [reduce, src_mul, src_tapeProj, src_id, one_mul]

@[simp, wt] theorem tgt_reduce (A) : (v.reduce h A).tgt = v.red h A := by
  rw [reduce, tgt_mul, tgt_tapeProj, tgt_id, red]

theorem reduce_on (A) : v.reduce h A :ₒ A ⟶ v.red h A := by wt

@[wt] theorem epi_reduce (A) : (v.reduce h A).Epi :=
  (v.epi_tapeProj h).mul_id _

theorem red_one : v.red h 1 = v.tape h := mul_one _

theorem reduce_one : v.reduce h 1 = v.tapeProj h := by
  rw [reduce, id_one, mul_one]

theorem exact_reduce (A) : Exact (v.incoming h A) (v.reduce h A) := by
  have ex := (v.exact_tapeProj h).mul_id_of_epi (v.epi_tapeProj h) A
  rw [incoming_one] at ex
  exact ex

theorem ker_reduce (A) : (v.reduce h A).ker = v.power h A :=
  (v.exact_reduce h A).eq.symm

theorem shortExact_reduce {h} (p : 0 ≤ h) (a : W.Bundle A) :
    ShortExact (v.incoming h A) (v.reduce h A) :=
  ⟨v.exact_reduce h A, v.mono_incoming p a, v.epi_reduce ..⟩

@[wt] theorem killed_red {h} (p : 0 ≤ h) (A) : v.Killed h (v.red h A) :=
  (v.killed_tape p).mul_right _

@[wt] theorem tor_red {h} (p : 0 ≤ h) (A) : W.Tor (v.red h A) :=
  (v.killed_red p A).tor

@[wt] theorem local_red {h} (p : 0 ≤ h) (A) : v.Local (v.red h A) :=
  (v.killed_red p A).isLocal

@[simp, wt] theorem red_zero (A) : v.red 0 A = 0 := by
  rw [red, tape_zero, zero_mul]

@[simp, wt] theorem red_zero_ob : v.red h 0 = 0 := mul_zero _

theorem red_of_neg {h} (n : h < 0) (A) : v.red h A = A := by
  rw [red, v.tape_of_neg n, one_mul]

theorem reduce_of_neg {h} (n : h < 0) (A) : v.reduce h A = A.id := by
  rw [reduce, v.tapeProj_of_neg n, one_mul]

theorem d_red {h} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by
  have e := W.d_shortExact (v.shortExact_reduce p a)
  rw [tgt_incoming, src_incoming, tgt_reduce, d_shift, mul_neg,
    neg_mul, add_assoc] at e
  exact (neg_add_eq_zero.mp (add_left_cancel ((add_zero _).trans e)).symm).symm

theorem d_tape {h} (p : 0 ≤ h) :
    W.d (v.tape h) = v.weight * h := by
  rw [← red_one, v.d_red p W.bundle_one, W.r_one, mul_one]

theorem red_ne_zero {h} (p : 0 < h) (a : W.Bundle A) (n : A ≠ 0) :
    v.red h A ≠ 0 := by
  intro z
  have t : 0 < W.d (v.red h A) := by
    rw [v.d_red p.le a]
    exact mul_pos (mul_pos v.pos p) (a.r_pos n)
  rw [z, W.d_zero] at t
  exact t.false

theorem red_not_bundle {h} (p : 0 ≤ h) (n : v.red h A ≠ 0) :
    ¬ W.Bundle (v.red h A) :=
  fun b => n (b.eq_zero (v.tor_red p A))

theorem tape_not_bundle {h} (p : 0 < h) : ¬ W.Bundle (v.tape h) := by
  intro b
  have t := v.d_tape p.le
  rw [b.eq_zero (v.tor_tape p.le), W.d_zero] at t
  exact (mul_pos v.pos p).ne t

/-! ## Strictness via roofs -/

theorem roof_tape {h} (p : 0 < h) :
    W.roof (v.tape h) = v.tapeProj h := by
  have n := v.tape_not_bundle p
  rw [tape_eq] at n ⊢
  rwₒ [W.roof_quot (by wt) n, W.roof_id W.bundle_one, comp_id, tapeProj_eq]

theorem central_tape : (v.tape h).Central := by
  rcases lt_trichotomy h 0 with n|rfl|p
  · rw [v.tape_of_neg n]
    exact central_one
  · rw [tape_zero]
    exact central_zero
  intro X
  apply apart_of_roof_apart
  · rw [(v.tor_tape p.le).eta]
    exact zero_apart _
  · rw [v.roof_tape p, src_tapeProj]
    exact one_apart _

theorem reduce_eq_proj (A) :
    v.reduce h A = A.proj (v.power h A) := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n, v.power_of_neg n, proj_bot]
  refine W.force_proj_tor (by wt) (v.epi_reduce ..) (v.ker_reduce ..) (v.tor_red p A) ?_
  intro b
  have pos : 0 < h := p.lt_of_ne (by rintro rfl; simp at b)
  rw [red] at b ⊢
  rwₒ [W.roof_mul b, v.roof_tape pos, reduce,
    mul_eq_comp (v.tapeProj h) (W.roof A), W.roof_tgt,
    src_tapeProj, id_one, one_mul]

theorem red_eq_quot (A) :
    v.red h A = A.quot (v.power h A) := by
  rw [← tgt_reduce, reduce_eq_proj, tgt_proj]

theorem roof_red (n : ¬ W.Bundle (v.red h A)) :
    W.roof (v.red h A) = v.reduce h A ⊚ W.roof A := by
  rw [red_eq_quot] at n ⊢
  rw [reduce_eq_proj]
  exact W.roof_quot (v.power_le ..) n

theorem roof_red_bundle {h} (p : h ≠ 0) (a : W.Bundle A) :
    W.roof (v.red h A) = v.reduce h A := by
  rcases p.lt_or_gt with n|p
  · rw [v.red_of_neg n, W.roof_id a, v.reduce_of_neg n]
  by_cases z : A = 0
  · rw [z, red_zero_ob, W.roof_id W.bundle_zero]
    have k := v.killed_zero p.le
    rw [reduce_eq_proj, k.power, proj_bot]
  rwₒ [v.roof_red h (v.red_not_bundle p.le (v.red_ne_zero p a z)), W.roof_id a, comp_id]

namespace Killed
variable {v h}

theorem red_eq (k : v.Killed h A) : v.red h A = A := by
  rw [red_eq_quot, k.power, quot_bot]

theorem reduce_eq (k : v.Killed h A) : v.reduce h A = A.id := by
  rw [reduce_eq_proj, k.power, proj_bot]

end Killed

theorem red_eq_band {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.red h A = W.band (v.shift (-h) A) A := by
  rw [red_eq_quot, power, v.incoming_eq_incl p a, band]

theorem reduce_eq_bandProj {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.reduce h A = W.bandProj (v.shift (-h) A) A := by
  rw [reduce_eq_proj, power, v.incoming_eq_incl p a, bandProj]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
