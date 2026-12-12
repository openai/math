module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.System
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Split

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus Nonstandard.RealAPI Nonstandard.ComplexAPI
variable [M : World] [Arith M] {k β γ : ★ ℝ}

theorem norm_pulse (k β : ★ ℝ) : cnorm (pulse k β) = sExp (-(k ^ β)) :=
  cnorm_of_nonneg (exp_pos _).le

theorem pulse_ne (k β : ★ ℝ) : pulse k β ≠ 0 := by
  rw [Ne,←cnorm_eq_zero,norm_pulse]
  exact (exp_pos _).ne'

theorem pulse_soft (hk : Huge k) (β : ★ ℝ) : Soft k (pulse k β) := by
  refine ⟨pulse_ne _ _,(Subpower.one hk).of_le ?_⟩
  rw [norm_pulse, ← exp_zero, exp_le_exp]
  exact neg_nonpos.mpr (rpow_pos_of_pos hk.pos _).le

theorem pulse_anti (hk : Huge k) (h : β ≤ γ) :
    cnorm (pulse k γ) ≤ cnorm (pulse k β) := by
  rw [norm_pulse,norm_pulse,exp_le_exp,neg_le_neg_iff]
  exact rpow_le_rpow_of_exponent_le hk.one_le h

theorem pulse_adjust (hk : Huge k) (hb : Limited β) {d : ★ ℝ} (hd : 0 < st d) :
    ∃ γ, Limited γ ∧ st γ = st β ∧
      cnorm (pulse k γ) = sExp (k ^ β) ^ (-d) := by
  have h := (limited_log hd).div_huge hk.log
  refine ⟨β + sLog d / sLog k,hb.add h.limited,by rw [hb.st_add h.limited,h.st_zero,add_zero], ?_⟩
  have e : k ^ (sLog d / sLog k) = d := by
    rw [rpow_def_of_pos hk.pos,mul_div_cancel₀ _ hk.log.ne_zero,exp_log (pos_of_st_pos hd)]
  rw [norm_pulse,rpow_add hk.pos,e,rpow_def_of_pos (exp_pos _),log_exp,mul_neg]

theorem pulse_square (hk : Huge k) (hb : Limited β) :
    ∃ γ, Limited γ ∧ st γ = st β ∧
      cnorm (pulse k γ) = cnorm (pulse k β * pulse k β) := by
  obtain ⟨γ,l,s,e⟩ := pulse_adjust hk hb (d:=2) (by norm_num)
  refine ⟨γ,l,s,e.trans ?_⟩
  rw [cnorm_mul,norm_pulse,←exp_add,rpow_def_of_pos (exp_pos _),log_exp]
  ring_nf

theorem pulse_larger (hk : Huge k) (hb : 0 < st β) {x : ★ ℝ} {d : ℝ} (hd : d < 0)
    (p : Cost (sExp (k ^ β)) d x) :
    ∃ γ, Limited γ ∧ st γ = st β ∧ x ≤ cnorm (pulse k γ) := by
  obtain ⟨e,l,rfl,h⟩ := (cost_iff_exponent (hk.rpow_of_st hb |>.exp)).mp p
  obtain ⟨γ,t,s,a⟩ := pulse_adjust hk (limited_of_st_ne_zero hb.ne')
    (d:=-e) (by simpa)
  rw [neg_neg] at a
  exact ⟨γ,t,s,h.trans_eq a.symm⟩

theorem pulse_smaller (hk : Huge k) (hb : 0 < st β) {x : ★ ℝ} (hx : 0 < x)
    (p : Poly (sExp (k ^ β)) x⁻¹) :
    ∃ γ, Limited γ ∧ st γ = st β ∧ cnorm (pulse k γ) ≤ x := by
  obtain ⟨n,h⟩ := p
  obtain ⟨γ,t,s,a⟩ := pulse_adjust hk (limited_of_st_ne_zero hb.ne')
    (d:=((n+1:ℕ) : ★ ℝ)) (by rw [st_natCast]; positivity)
  refine ⟨γ,t,s,?_⟩
  have g := (hk.rpow_of_st hb).exp
  rw [a,rpow_neg g.nonneg,rpow_natCast]
  exact (inv_le_of_inv_le₀ hx (h.trans (pow_le_pow_right₀ g.one_le n.le_succ)))

theorem pulse_zero (hk : Huge k) {x : ★ ℝ} (hx : 0 < x)
    (p : Subpower k (sLog x⁻¹)) :
    ∃ β, Listen β ∧ Tiny β ∧ cnorm (pulse k β) ≤ x := by
  obtain ⟨y,t,h⟩ := (subpower_iff_tiny hk).mp p
  have a := t.abs
  refine ⟨|y|,⟨abs_nonneg _,a.limited,by rw [a.st_zero]; norm_num⟩,a,?_⟩
  rw [log_inv] at h
  rw [norm_pulse, ← exp_log hx,exp_le_exp]
  linarith [rpow_le_rpow_of_exponent_le hk.one_le (le_abs_self y)]

end OAI.AlgebraicGeometry.ZilberPink.Grid
