module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Separated scales in the placement construction

`Zoom` fixes the supply index S and the small pitch b.
`Depth` fixes K, determining the width r and archive length T.

* Basis data (including S) is at level 1/`spare`.
* Macroscopic data is at level 2/`mac`. b is tiny compared with this.
* `subp` and `poly` allow subpower resp. polynomial losses in 1/b.
* At deep K, r is negligible even with `far` losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra

class Zoom where
  S : Hy ℕ
  b : Hy ℝ

class Depth where
  K : Hy ℕ

namespace Zoom

open Depth

section
variable [Zoom]

class Early : Prop where
  Slim : ¬ Std 0 S
  Sstd : Std 1 S
  bsep : Huge 2 b⁻¹

variable [Depth]

class Slow : Prop where
  Kone : Ev (1 ≤ K)
  Kle : Ev ((K : ℝ) ≤ (S : ℝ) ^ (0.001 : ℝ))

class Deep : Prop where
  Klim : ¬ Std 0 K

def r : Hy ℝ := b ^ K

def T : Hy ℝ := (S : ℝ) ^ (0.001 : ℝ) * Real.log r⁻¹

abbrev spare := Budget.level 1
abbrev mac := Budget.level 2
abbrev subp := Budget.subpow 0 b⁻¹
abbrev poly := Budget.poly 0 b⁻¹

/-- The intermediate base for far losses. -/
def long : Hy ℝ := b⁻¹ ^ Real.sqrt K

abbrev far := Budget.poly 0 long

end

export Early (Slim Sstd bsep)
export Slow (Kone Kle)
export Deep (Klim)

lemma spare_mac : spare ≤ mac := Budget.level_mono (by decide)

private lemma tick_huge {i} {x : Hy ℝ} (h : Huge i x) :
    1 ≺[Budget.level i] x := by
  rw [Budget.StrictBound, Budget.bound_one]
  rintro ⟨C, hC, g⟩
  apply ev_not.mp _ g
  filter_upwards [h C hC] with j e
  exact (e.trans_le (le_abs_self _)).not_ge

private lemma tick_zero {x : Hy ℝ} (h : Huge 0 x) : 1 ≺ x := by
  have g := tick_huge h
  rw [Budget.level_zero] at g
  ugrow [g]

lemma S_tick [Zoom] [Early] : Ev (0 < (S : ℝ)) ∧ 1 ≺ ↑S ∧ (↑S ≐[spare] 1) := by
  have h := huge_natCast_iff (k := 0) |>.mpr Slim
  ugrow [h.pos, tick_zero h, (Sstd.map Nat.cast).level_bound]

variable [Zoom]

lemma subp_poly : subp ≤ poly := Budget.subpow_le_poly ..

variable [Early]

lemma S_huge : Huge 0 ↑S := huge_natCast_iff.mpr Slim

lemma b_huge : Huge 0 b⁻¹ := bsep.of_level (by decide)

lemma b_pos : Ev (0 < b) := b_huge.pos.mono inv_pos.mp

lemma b_lt : Ev (b < 1) := by ugrow [b_huge.one_lt]

lemma b_small : b ≺[subp] 1 := by ugrow [b_huge.one_strict]

lemma b_poly : b ≐[poly] 1 := by ugrow [b_huge.same_poly]

lemma mac_subp : mac ≤ subp := by
  rintro x ⟨C, hC, h⟩
  refine b_huge.subpow_ok_iff.mpr fun ε he hp ↦ ?_
  filter_upwards [h, (bsep.rpow (he.mono (by decide)) hp) C hC] with i h g using h.trans g.le

lemma b_tick : Ev (0 < b) ∧ b ≺[subp] 1 ∧ b ≐[poly] 1 := ⟨b_pos, b_small, b_poly⟩

lemma exp_subp {x : Hy ℝ} (hx : x ≺ Real.log b⁻¹) :
    Real.exp x ≐[subp] 1 := by
  have h : Real.exp |x| ≲[subp] 1 := by
    rw [Budget.bound_one, b_huge.subpow_ok_iff]
    intro ε hε p
    have hx' : x ≺[Budget.level 0] Real.log b⁻¹ := by rw [Budget.level_zero]; ugrow [hx]
    filter_upwards [Budget.strict_level_iff.mp hx' ε hε p, bsep.pos, bsep.log.pos] with i h bpos lpos
    rw [abs_of_pos lpos, mul_comm] at h
    rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos bpos, Real.exp_le_exp]
    exact h.le
  have g : Ev (0 < Real.exp x ∧ Real.exp x ≤ Real.exp |x| ∧ (Real.exp x)⁻¹ ≤ Real.exp |x|) :=
    .of_forall ⟨Real.exp_pos _, Real.exp_le_exp.mpr (le_abs_self _),
      by rw [← Real.exp_neg, Real.exp_le_exp]; exact neg_le_abs _⟩
  ugrow [h, g]

variable [Depth]

lemma r_pos : Ev (0 < r) := b_pos.mono fun h ↦ pow_pos h _

variable [Slow]

lemma Kstd : Std 1 K := std_nat_iff.mpr
  ⟨(S : ℝ) ^ (0.001 : ℝ), by ustd [Sstd], Kle.mono fun h ↦ by rwa [abs_of_nonneg (Nat.cast_nonneg K)]⟩

lemma r_le : Ev (r ≤ b) := by
  filter_upwards [b_pos, b_lt, Kone] with i p q k using pow_le_of_le_one p.le q.le (by omega)

lemma r_lt : Ev (r < 1) := by ugrow [r_le, b_lt, r_pos]

lemma r_huge : Huge 2 r⁻¹ := bsep.mono (by ugrow [b_pos, r_le, r_pos])

lemma long_ge : Ev (b⁻¹ ≤ long) := by
  filter_upwards [b_huge.one_lt, Kone] with i h hk
  exact Real.self_le_rpow_of_one_le h.le (Real.one_le_sqrt.mpr (by exact_mod_cast hk))

lemma long_huge : Huge 0 long := b_huge.mono long_ge

lemma poly_far : poly ≤ far := by
  apply (b_huge.poly_le_iff (Budget.poly_powers _ long)).mpr
  ugrow [long_huge.same_poly, long_ge, b_pos]

omit [Early] [Slow] in
lemma log_r : Ev (Real.log r⁻¹ = K * Real.log b⁻¹) :=
  .of_forall (by intro; unfold r; rw [← inv_pow, Real.log_pow])

lemma log_r_tick :
    Ev (0 < Real.log r⁻¹) ∧ 1 ≺[mac] Real.log r⁻¹ ∧ Real.log r⁻¹ ≐[subp] 1 := by
  ugrow [r_huge.log.pos, tick_huge r_huge.log, log_r, (Kstd.map Nat.cast).level_bound,
    b_huge.log_subpow, spare_mac, mac_subp]

lemma T_tick :
    Ev (0 < T) ∧ 1 ≺[mac] T ∧ T ≐[subp] 1 ∧ Real.log r⁻¹ ≺ T := by
  unfold T
  ugrow [log_r_tick, S_tick, spare_mac, mac_subp]

lemma exp_short {x : Hy ℝ} (hx : x ≲ T * ((S : ℝ) ^ (-(1/100 : ℝ)))) :
    Real.exp x ≐[subp] 1 := by
  apply exp_subp
  unfold T at hx
  ugrow [hx, S_tick, log_r, Kle, (show Ev (0 ≤ (K : ℝ)) from .of_forall (Nat.cast_nonneg _)),
    bsep.log.pos]

lemma exp_tail {x : Hy ℝ} (hx : T ≲ x) (hp : Ev (0 < x)) (m : ℝ) :
    Ev (Real.exp (-x) < r ^ m) := by
  have h : Ev (Real.log r⁻¹ * m < x) := by ugrow [hx, hp, T_tick]
  filter_upwards [h, r_pos] with i h pos
  rw [Real.log_inv, neg_mul] at h
  rwa [Real.rpow_def_of_pos pos, Real.exp_lt_exp, neg_lt]

lemma r_tick : Ev (0 < r ∧ r ≤ b) := r_pos.and r_le

variable [Deep]

omit [Slow] [Early] [Zoom] in
lemma K_huge : Huge 0 ↑K := huge_natCast_iff.mpr Klim

lemma long_tick :
    Ev (0 < long) ∧ 1 ≺[poly] long ∧ long ≐[far] 1 := by
  refine ⟨long_huge.pos, b_huge.strict_poly_iff.mpr (fun d hd ↦ ?_), long_huge.same_poly⟩
  filter_upwards [bsep.one_lt, K_huge _ (hd.map (·^2))] with i h hs
  rw [abs_one, mul_one]
  exact (Real.rpow_lt_rpow_of_exponent_lt h (Real.lt_sqrt_of_sq_lt hs)).trans_le (le_abs_self _)

lemma r_small : r ≺[far] 1 := by
  have h : 1 ≺[far] r⁻¹ := long_huge.strict_poly_iff.mpr fun d hd ↦ by
    filter_upwards [bsep.one_lt, K_huge.pos, K_huge _ (hd.map (·^2))] with i h p hs
    unfold long r
    rw [abs_one, mul_one, ← Real.rpow_mul (one_pos.trans h).le,
      ← inv_pow, ← Real.rpow_natCast]
    refine (Real.rpow_lt_rpow_of_exponent_lt h ?_).trans_le (le_abs_self _)
    exact (mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt hs) (Real.sqrt_pos.mpr p)).trans_le
      (Real.mul_self_sqrt p.le).le
  ugrow [h]

end Zoom

open Zoom

/-- Like `ugrow`; automatically adds budget order facts and facts on b. -/
scoped macro &"tempoB" "[" hs:term,* "]" : tactic =>
  `(tactic| ugrow [spare_mac, mac_subp, subp_poly, b_tick, $hs,*])

/-- Like `tempoB`, through `[Slow]`, also adding facts on r. -/
scoped macro &"tempoR" "[" hs:term,* "]" : tactic =>
  `(tactic| tempoB [poly_far, r_tick, $hs,*])

/-- Like `tempoR`, through `[Deep]`. -/
scoped macro &"tempo" "[" hs:term,* "]" : tactic =>
  `(tactic| tempoR [r_small, $hs,*])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
