module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action.Dial

/-!
# Scaled coefficients for a pair of short sites

One link between short sites includes a long station between them.
Here we define the scales and coefficients used to put its action
in approximate polynomial form. Verification that these coefficients
occur as intended is later in the proof. Here we have their sizes and
how fast they vary across the stages of tuning.

Correspondence with the calculation in §§ “Choosing the short and long
excursions”, “Resonance of the alternating mode”:

* `alpha` absorbs the long center Hessian including the factor two;
  `t` as in the text; `T` needs no correction in our version.
* `D` is half the alternating-mode stiffness in dimensionless
  coordinates; `S` corresponds to R (rescaled off-diagonal stiffness).
* Of the two quartic coefficients, `P` is the relevant one for the
  alternating mode (twice the Q in the text to leading order);
  `Q` is another coupling needed in the pointwise expansions.
* `amp` is our chosen alternating excitation. With `adjust` we tune
  the diagonal stiffness to get the desired amplitude up to the
  necessary precision.

Existence of a setting with all the desired tuning is next.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action

open Ul
open scoped Gauge Pair Close

section
variable [World] [Context]

section
variable (z : Ul Dial)

def alpha := (2 * Guu (anchor z))⁻¹
def i := Gssss (anchor z) / 6

/-- Dimensionless wind derivative. -/
def stiffness (b : Ul ℝ) := Lj / Lf * rate b

def T := (stiffness β⟦z⟧)⁻¹
def t := (stiffness γ⟦z⟧ + 2 * Gmm (anchor z))⁻¹

def P := 4 * i z * T z * v⟦z⟧² / h⟦z⟧²
def Q := 2 * alpha z * T z * v⟦z⟧²

def Z := -alpha z * g⟦z⟧ * v⟦z⟧
def N := T z * (Z z)²

def D := a⟦z⟧ - 2 * t z * k⟦z⟧²
def S := (-alpha z * g⟦z⟧² + t z * k⟦z⟧²) / N z

def amp := -S z / 4 + 1/2 + Q z * (S z)² / 32 - (h₀ / 4) / S z

/-- Target for Gss. -/
def adjust := 2 * t z * k⟦z⟧² - N z * P z * (amp z)²

end

def resonanceDen (U : Ul ℝ) (z : Ul Dial) :=
  alpha z + U * T z * (alpha z)² * v⟦z⟧²

def resonanceRoot (U : Ul ℝ) (z : Ul Dial) :=
  sqrt (t z / resonanceDen U z)

/-- Target for Gsu, aiming for `S=U`. -/
def matchG (U : Ul ℝ) (z : Ul Dial) :=
  k⟦z⟧ * resonanceRoot U z

variable {z z' : Ul Dial} {d U : Ul ℝ}

/-! ## Stable range

In this range Gsu is small but we don't yet take a lower bound, so
we don't divide by N.
-/

namespace Stable
variable (hz : Stable z)
include hz

theorem v_unit : v⟦z⟧ ≍' δ 1 := Glu_size hz.here hz.g_small

theorem k_unit : k⟦z⟧ ≍' 1 := by trop [Gsm_close hz.here]

theorem h_unit : h⟦z⟧ ≍' 1 := by trop [Gssu_close hz.here]

theorem alpha_pos : 0 < alpha z := by unfold alpha; trop [Guu_close hz.here]

theorem alpha_unit : alpha z ≍' 1 := by unfold alpha; trop [Guu_close hz.here]

theorem i_neg : i z < 0 := by unfold i; trop [Gssss_close hz.here]

theorem i_unit : i z ≍' 1 := by unfold i; trop [Gssss_close hz.here]

theorem T_pos : 0 < T z :=
  inv_pos.mpr (mul_pos (div_pos Lj_pos Lf_pos) hz.rateS_pos)

theorem short_unit : stiffness β⟦z⟧ ≍' δ (2 - Exp.p) := by
  grade tiny [units, hz.rateS] unfolding [stiffness]

theorem T_unit : T z ≍' δ (Exp.p - 2) := by
  grade tiny [hz.short_unit] unfolding [T]

theorem long_pos : 0 < stiffness γ⟦z⟧ := mul_pos (div_pos Lj_pos Lf_pos) hz.rateL_pos

theorem long_unit : stiffness γ⟦z⟧ ≍' δ (-Exp.n) := by
  grade tiny [units, hz.rateL] unfolding [stiffness]

theorem t_den_unit :
    stiffness γ⟦z⟧ + 2 * Gmm (anchor z) ≍' δ (-Exp.n) := by
  grade tiny [hz.long_unit, (value (Gmm_good hz.here)).mono (show ⊥ ≤ c.g from bot_le)]

theorem t_unit : t z ≍' δ Exp.n := by
  grade tiny [hz.t_den_unit] unfolding [t]

theorem t_pos : 0 < t z := by
  have h : 1 ≺' stiffness γ⟦z⟧ := by grade tiny [hz.long_unit]
  unfold t
  trop [hz.long_pos, h, value (Gmm_good hz.here)]

theorem P_unit : P z ≍' δ Exp.p := by
  grade tiny [hz.v_unit, hz.h_unit, hz.i_unit, hz.T_unit] unfolding [P]

theorem P_neg : P z < 0 := by
  unfold P
  trop [hz.v_unit, hz.h_unit, hz.i_neg, hz.T_pos]

theorem Q_unit : Q z ≍' δ Exp.p := by
  grade tiny [hz.alpha_unit, hz.T_unit, hz.v_unit] unfolding [Q]

/-- Bundle of grades. -/
theorem base_rates :
    alpha z ≍' 1 ∧ i z ≍' 1 ∧ k⟦z⟧ ≍' 1 ∧ v⟦z⟧ ≍' δ 1 ∧ h⟦z⟧ ≍' 1 ∧
    T z ≍' δ (Exp.p - 2) ∧ t z ≍' δ Exp.n ∧
    P z ≍' δ Exp.p ∧ Q z ≍' δ Exp.p :=
  ⟨hz.alpha_unit, hz.i_unit, hz.k_unit, hz.v_unit, hz.h_unit,
    hz.T_unit, hz.t_unit, hz.P_unit, hz.Q_unit⟩

section
variable (m : Step d z z')
include m

private theorem crude {f : Ul Window → Ul ℝ} (h : Good ⊥ ⊤ f (anchor z) 1) :
    sec d (f (anchor z)) (f (anchor z')) ≼' 1 :=
  (hz.toInitial.sec_bound (hz.next m).toInitial m.toMove h).mono bot_le

private theorem first_changes :
    sec d (alpha z) (alpha z') ≼' 1 ∧ sec d (i z) (i z') ≼' 1 ∧
    sec d k⟦z⟧ k⟦z'⟧ ≼' 1 ∧ sec d g⟦z⟧ g⟦z'⟧ ≼' 1 ∧
    sec d v⟦z⟧ v⟦z'⟧ ≼' 1 ∧ sec d h⟦z⟧ h⟦z'⟧ ≼' 1 := by
  have hb : 2 * Guu (anchor z) ≍' 1 ∧ 2 * Guu (anchor z') ≍' 1 := by
    trop [Guu_close hz.here, Guu_close (hz.next m).here]
  unfold alpha i
  rw [sec_inv (by grade tiny [hb]) (by grade tiny [hb]), sec_const, sec_div_const]
  grade tiny [hb, hz.crude m (Guu_good hz.here), hz.crude m (Gssss_good hz.here),
    hz.crude m (Gsm_good hz.here), hz.crude m (Gsu_good hz.here),
    hz.crude m (Glu_good hz.here), hz.crude m (Gssu_good hz.here)]

theorem T_change : sec d (T z) (T z') ≼' δ (Exp.p - 2) := by
  have hd : sec d (stiffness β⟦z⟧) (stiffness β⟦z'⟧) ≼' δ (2 - Exp.p) := by
    unfold stiffness
    rw [sec_const]
    grade tiny [units, hz.rateS_sec m]
  have h := hz.short_unit
  have h' := (hz.next m).short_unit
  unfold T
  rw [sec_inv (by grade tiny [h]) (by grade tiny [h'])]
  grade tiny [h, h', hd]

theorem t_change : sec d (t z) (t z') ≼' δ (Exp.n - Exp.L) := by
  have hd : sec d (stiffness γ⟦z⟧) (stiffness γ⟦z'⟧) ≼' δ (-Exp.n - Exp.L) := by
    unfold stiffness
    rw [sec_const]
    grade tiny [units, hz.rateL_sec m]
  have h := hz.t_den_unit
  have h' := (hz.next m).t_den_unit
  unfold t
  rw [sec_inv (by grade tiny [h]) (by grade tiny [h']), sec_add, sec_const]
  grade tiny [h, h', hd, hz.crude m (Gmm_good hz.here)]

theorem P_change : sec d (P z) (P z') ≼' δ (Exp.p - 1) := by
  have hz' := hz.next m
  unfold P
  rw [sec_div (by grade tiny [hz.h_unit]) (by grade tiny [hz'.h_unit]),
    sec_mul, sec_mul, sec_const, sec_sq, sec_sq]
  grade tiny [hz.base_rates, hz'.base_rates, hz.first_changes m, hz.T_change m]

theorem Q_change : sec d (Q z) (Q z') ≼' δ (Exp.p - 1) := by
  unfold Q
  rw [sec_mul, sec_mul, sec_const, sec_sq]
  grade tiny [hz.base_rates, (hz.next m).base_rates, hz.first_changes m, hz.T_change m]

end

/-! ## Resonance shift -/

variable (hU : U ≍' δ (-Exp.χ))
include hU

theorem den_unit : resonanceDen U z ≍' 1 := by
  grade tiny [hz.base_rates, hU] unfolding [resonanceDen]

theorem den_pos : 0 < resonanceDen U z := by
  have h : resonanceDen U z - alpha z ≺' alpha z := by
    grade tiny [hz.base_rates, hU] unfolding [resonanceDen]
  trop [h, hz.alpha_pos]

theorem root_sq : (resonanceRoot U z)² = t z / resonanceDen U z := by
  unfold resonanceRoot
  transfer [(div_pos hz.t_pos (hz.den_pos hU)).le]
  exact Real.sq_sqrt

theorem root_pos : 0 < resonanceRoot U z := by
  unfold resonanceRoot
  trop [hz.t_pos, hz.den_pos hU]

theorem root_unit : resonanceRoot U z ≍' δ (Exp.n / 2) := by
  have h : (resonanceRoot U z)² ≍' (δ (Exp.n / 2))² := by
    grade tiny [hz.root_sq hU, hz.den_unit hU, hz.t_unit]
  trop [h]

theorem match_unit : matchG U z ≍' δ (Exp.n / 2) := by
  grade tiny [hz.k_unit, hz.root_unit hU] unfolding [matchG]

theorem den_change (m : Step d z z') :
    sec d (resonanceDen U z) (resonanceDen U z') ≼' 1 := by
  unfold resonanceDen
  rw [sec_add, sec_mul, sec_mul, sec_const, sec_sq, sec_sq]
  grade tiny [hU, hz.base_rates, (hz.next m).base_rates, hz.first_changes m, hz.T_change m]

theorem root_change (m : Step d z z') :
    sec d (resonanceRoot U z) (resonanceRoot U z') ≺' 1 := by
  have hz' := hz.next m
  have h : sec d ((resonanceRoot U z)²) ((resonanceRoot U z')²) ≺' resonanceRoot U z := by
    rw [hz.root_sq hU, hz'.root_sq hU, sec_div (hz.den_pos hU).ne' (hz'.den_pos hU).ne']
    grade tiny [hz.root_unit hU, hz.den_unit hU, hz'.den_unit hU, hz.t_unit,
      hz.den_change hU m, hz.t_change m]
  rw [sec_sq] at h
  trop [h, hz.root_pos hU, hz'.root_pos hU]

theorem match_change (m : Step d z z') : sec d (matchG U z) (matchG U z') ≺ₙ 1 := by
  refine Gauge.LT.mono (g := c.g) ?_ bot_le
  unfold matchG
  rw [sec_mul]
  grade tiny [hz.first_changes m, hz.k_unit, (hz.next m).root_unit hU, hz.root_change hU m]

end Stable

/-! ## Near resonance -/

structure Locked (z : Ul Dial) : Prop extends Stable z where
  g_unit : g⟦z⟧ ≍' δ (Exp.n / 2)

/-- Steps around a resonant configuration. -/
structure Mini (d : Ul ℝ) (z z' : Ul Dial) : Prop extends Move d z z' where
  size : d ≼' δ 12

theorem Mini.step (m : Mini d z z') : Step d z z' :=
  ⟨m.toMove, by grade tiny [m.size]⟩

namespace Locked
variable (hz : Locked z)
include hz

theorem next (m : Mini d z z') : Locked z' := by
  refine ⟨hz.toStable.next m.step, ?_⟩
  grade tiny [hz.g_unit, hz.first_changes m.step, m.size,
    sec_shift (x := g⟦z⟧) (x' := g⟦z'⟧) m.ne]

theorem Z_unit : Z z ≍' δ (Exp.n / 2 + 1) := by
  grade tiny [hz.g_unit, hz.base_rates] unfolding [Z]

theorem N_unit : N z ≍' δ (Exp.n + Exp.p) := by
  grade tiny [hz.T_unit, hz.Z_unit] unfolding [N]

theorem N_pos : 0 < N z :=
  mul_pos hz.T_pos (sq_pos_of_ne_zero (by grade tiny [hz.Z_unit]))

variable (m : Mini d z z')
include m

theorem Z_change : sec d (Z z) (Z z') ≼' δ 1 := by
  unfold Z
  rw [sec_mul, sec_mul, sec_neg]
  grade tiny [hz.base_rates, hz.g_unit, (hz.next m).base_rates,
    (hz.next m).g_unit, hz.first_changes m.step]

theorem N_change : sec d (N z) (N z') ≼' δ (Exp.n / 2 + Exp.p) := by
  unfold N
  rw [sec_mul, sec_sq]
  grade tiny [hz.Z_unit, (hz.next m).Z_unit, hz.T_unit, hz.T_change m.step, hz.Z_change m]

theorem S_change : sec d (S z) (S z') ≼' δ (-(Exp.n / 2 + Exp.p)) := by
  have hz' := hz.next m
  unfold S
  rw [sec_div hz.N_pos.ne' hz'.N_pos.ne', sec_add, sec_mul, sec_mul, sec_neg, sec_sq, sec_sq]
  grade tiny [hz.base_rates, hz.g_unit, hz'.base_rates, hz'.g_unit, hz.N_unit, hz'.N_unit,
    hz.N_change m, hz.first_changes m.step, hz.t_change m.step]

end Locked

theorem Stable.resonance (hz : Stable z)
    (hU : U ≍' δ (-Exp.χ)) (hg : g⟦z⟧ = matchG U z) :
    Locked z ∧ S z = U := by
  have hl : Locked z := ⟨hz, hg.symm ▸ hz.match_unit hU⟩
  refine ⟨hl, ?_⟩
  rw [S, div_eq_iff hl.N_pos.ne', N, Z, hg, matchG, mul_pow, mul_pow, mul_pow, mul_pow,
    hz.root_sq hU]
  grade tiny [hU, hz.base_rates] unfolding [resonanceDen]

/-- Ready for the final rounding. -/
structure Primed (z : Ul Dial) : Prop extends Locked z where
  S_unit : S z ≍' δ (-Exp.χ)
  soft : P z * (S z)³ - H₀ ≼' δ 0.2

theorem Stable.prime (hz : Stable z) (hU : U ≍' δ (-Exp.χ))
    (hc : P z * U³ = H₀) (m : Step d z z') (hg : g⟦z'⟧ = matchG U z') :
    Primed z' := by
  obtain ⟨hl, hs⟩ := (hz.next m).resonance hU hg
  exact ⟨hl, hs.symm ▸ hU, by
    rw [hs, ← hc]
    grade tiny [hU, hz.P_change m, m.size, sec_shift (x := P z) (x' := P z') m.ne]⟩

namespace Primed
variable (hz : Primed z)
include hz

theorem S_neg : S z < 0 := by
  trop [hz.soft, tiny, H_unit, Hpos, hz.P_neg]

theorem next (m : Mini d z z') : Primed z' := by
  have hs := sec_shift (x := S z) (x' := S z') m.ne
  have hl : S z' ≍' δ (-Exp.χ) := by grade tiny [hs, hz.S_unit, hz.S_change m, m.size]
  refine ⟨hz.toLocked.next m, hl, ?_⟩
  have he : P z' * (S z')³ - P z * (S z)³ ≼' δ 0.2 := by
    grade tiny [hs, hz.S_unit, hz.S_change m, m.size, hz.P_unit, hz.P_change m.step,
      sec_shift (x := P z) (x' := P z') m.ne]
  rw [← sub_add_sub_cancel _ (P z * (S z)³)]
  trop [he, hz.soft]

theorem amp_unit : amp z ≍' δ (-Exp.χ) := by
  grade tiny [hz.S_unit, hz.Q_unit, h_le] unfolding [amp]

theorem adjust_size : adjust z ≼' δ Exp.n := by
  grade tiny [hz.base_rates, hz.N_unit, hz.amp_unit] unfolding [adjust]

variable (m : Mini d z z')
include m

theorem amp_change : sec d (amp z) (amp z') ≼' δ (-(Exp.n / 2 + Exp.p)) := by
  have hz' := hz.next m
  unfold amp
  rw [sec_sub, sec_add, sec_add, sec_div_const, sec_neg, sec_self, sec_div_const,
    sec_mul, sec_sq, sec_div hz.S_neg.ne hz'.S_neg.ne, sec_self]
  grade tiny [hz.S_unit, hz'.S_unit, hz.S_change m, h_le, hz.Q_unit, hz.Q_change m.step]

theorem adjust_change : sec d (adjust z) (adjust z') ≺ₙ 1 := by
  refine Gauge.LT.mono (g := c.g) ?_ bot_le
  have hz' := hz.next m
  unfold adjust
  rw [sec_sub, sec_mul, sec_const, sec_sq, sec_mul, sec_mul, sec_sq]
  grade tiny [hz.base_rates, hz'.base_rates, hz.first_changes m.step, hz.t_change m.step,
    hz.N_unit, hz.N_change m, hz.P_change m.step, hz.amp_unit, hz'.amp_unit, hz.amp_change m]

end Primed

/-! ## Internality of targets -/

/-- Internality of an explicit combination. Substitute witnesses for the
given `Internal` hypotheses in order, then transfer. -/
scoped macro "via_internal" "[" hs:term,* "]" : tactic => do
  let mut result ← `(tactic| (transfer; trivial))
  for h in hs.getElems.reverse do
    result ← `(tactic| (
      obtain ⟨_, he⟩ := $h
      rw [← he]
      $result:tactic))
  return result

theorem matchG_internal (U : Ul ℝ) : Internal (matchG U) := by
  unfold matchG resonanceRoot resonanceDen alpha T t stiffness
  via_internal [(Gsm_good near_ref).internal, (Glu_good near_ref).internal,
    (Guu_good near_ref).internal, (Gmm_good near_ref).internal]

theorem adjust_internal : Internal adjust := by
  unfold adjust amp S N Z P Q alpha i T t stiffness
  via_internal [(Gsm_good near_ref).internal, (Glu_good near_ref).internal,
    (Guu_good near_ref).internal, (Gmm_good near_ref).internal,
    (Gsu_good near_ref).internal, (Gssu_good near_ref).internal,
    (Gssss_good near_ref).internal]

end

variable [World]

open scoped Real

def turns (k : Ul ℤ) := std (2 * π) * (std (Int.cast : ℤ → ℝ) k)

private theorem jump (w : Ul ℝ) : ∃ k, 0 < turns k - w ∧ turns k - w ≍ₙ 1 := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, 1 ≤ turns k - w ∧ turns k - w < std (1 + 2 * π) := by
    unfold turns
    transfer
    generalize _root_.OAI.MathematicalPhysics.NewtonianGravity.Ul.rep w _ = x
    have hp : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
    refine ⟨⌈(1 + x) / (2 * π)⌉, ?_, ?_⟩
    · rw [le_sub_iff_add_le, mul_comm, ← div_le_iff₀ hp]
      exact Int.le_ceil _
    · rw [sub_lt_iff_lt_add, add_right_comm, mul_comm, ← lt_div_iff₀ hp, add_div _ (2 * π),
        div_self hp.ne']
      exact Int.ceil_lt_add_one _
  have hb : std (1 + 2 * π) ≼ₙ 1 := by grade []
  exact ⟨k, zero_lt_one.trans_le hk, by trop [hk, hk', hb]⟩

private theorem cubeRoot {x : Ul ℝ} (hx : x < 0) : ∃ y, y³ = x := by
  transfer [hx]
  intro hx
  have h := Real.rpow_inv_natCast_pow (neg_nonneg.mpr hx.le) (show (3 : ℕ) ≠ 0 by decide)
  have ho : Odd (3 : ℕ) := ⟨1, rfl⟩
  exact ⟨-_, (ho.neg_pow _).trans ((congrArg Neg.neg h).trans (neg_neg _))⟩

/-! ## The first systems -/

-- Rows normalized so that β row `b` prioritizes short winding in stages 1,2.
private def rows (a g b : Ul ℝ) : Ul Dial :=
  pair (2 * a + 4 * g) (pair b (b - (4 * a + 16 * g)))

private theorem rows_zero {a g b : Ul ℝ} (h : rows a g b = 0) :
    a = 0 ∧ g = 0 ∧ b = 0 := by
  have ha : a = τ⟦rows a g b⟧ - (β⟦rows a g b⟧ - γ⟦rows a g b⟧) / 4 := by
    pgrade [] unfolding [rows]
  have hg : g = -τ⟦rows a g b⟧ / 4 + (β⟦rows a g b⟧ - γ⟦rows a g b⟧) / 8 := by
    pgrade [] unfolding [rows]
  have hb : b = β⟦rows a g b⟧ := by pgrade [] unfolding [rows]
  rw [h] at ha hg hb
  pgrade [ha, hg, hb]

variable [Context]

private def start (z : Ul Dial) :=
  rows a⟦z⟧ g⟦z⟧ ((4 * a⟦z⟧ + 16 * g⟦z⟧) + γ⟦z⟧)

private theorem start_slope : SlopeId origin 1 start := by
  intro z z' ha ha' d hm _
  have hz : Initial z := ⟨ha⟩
  have hz' : Initial z' := ⟨ha'⟩
  simp only [start, rows, fst_pair, snd_pair, sec_add, sec_sub, sec_const]
  grade [hz.a_slope hz' hm, hz.g_slope hz' hm]

private theorem initial_solve :
    ∃ z, Initial z ∧ a⟦z⟧ = 0 ∧ g⟦z⟧ = 0 ∧ γ⟦z⟧ = 0 := by
  have hi : Internal start := by
    unfold start rows
    via_internal [(Gss_good near_ref).internal, (Gsu_good near_ref).internal]
  have hf : un (start origin) ≺ₙ 1 := by
    have h := origin_initial.here
    pgrade [Gss_small h, Gsu_small h] unfolding [start, rows, origin]
  obtain ⟨z, hz, he, _⟩ := start_slope.solve hi hf
  obtain ⟨h₁, h₂, h₃⟩ := rows_zero he
  rw [h₁, h₂, mul_zero, mul_zero, zero_add, zero_add] at h₃
  exact ⟨z, ⟨hz⟩, h₁, h₂, h₃⟩

section
variable (x : Ul Dial) (w : Ul ℝ) (corr : Ul Dial → Ul ℝ)

/-- Short phase and the two resonances with a correction to the latter. -/
private def shortSystem (z : Ul Dial) :=
  rows a⟦z⟧ (g⟦z⟧ - corr z) (countS x w z)

private theorem short_internal (hi : Internal corr) : Internal (shortSystem x w corr) := by
  unfold shortSystem rows
  via_internal [(Gss_good near_ref).internal, (Gsu_good near_ref).internal, hi,
    countS_internal x w]

variable {x} {r : Ul ℝ}

private theorem short_slope (hx : Initial x) (hr : r ≺' 1)
    (hc : ∀ z z', Around x r z → ∀ d, Move d z z' → d ≺ₙ r → sec d (corr z) (corr z') ≺ₙ 1) :
    SlopeId x r (shortSystem x w corr) := by
  intro z z' ha ha' d hm hd
  have hz := hx.follow ha.move (hr.mono bot_le)
  have hz' := hx.follow ha'.move (hr.mono bot_le)
  simp only [shortSystem, rows, fst_pair, snd_pair, sec_add, sec_sub, sec_const]
  grade [hz.a_slope hz' hm, hz.g_slope hz' hm, hc z z' ha d hm hd,
    hz.countS_slope hz' ha hm hd hr w]

end

/-! ## Round the short winding -/

private theorem short_solve :
    ∃ z k, Stable z ∧ a⟦z⟧ = 0 ∧ g⟦z⟧ = 0 ∧ phS z = turns k := by
  obtain ⟨x, hx, hx₁, hx₂, hx₃⟩ := initial_solve
  obtain ⟨k, hp, hgap⟩ := jump (phS x)
  let d := (turns k - phS x) / rate β⟦x⟧
  let f := shortSystem x (turns k) (fun _ => 0)
  have hd : 0 < d := div_pos hp hx.rateS_pos
  have hs : d ≍' δ Exp.L := by
    unfold d
    trop [hgap, hx.rateS]
  have hd' : d ≺ₙ δ 1 := (show d ≺' δ 1 by grade tiny [hs]).mono bot_le
  have h0 : f x = pair 0 (pair (-d) (-d)) := by
    pgrade tiny [hx₁, hx₂, hx.rateS] unfolding [f, shortSystem, rows, countS, d]
  have slope : SlopeId x (δ 1) f :=
    short_slope _ _ hx tiny (by intros; rw [sec_self]; trop)
  have hi : Internal f := short_internal _ _ _ (by transfer; trivial)
  have hsmall : un (f x) ≼ₙ d := by rw [h0]; trop
  obtain ⟨z, hz, he, hm⟩ := slope.solve hi (hsmall.trans_lt hd')
  obtain ⟨h₁, h₂, h₃⟩ := rows_zero he
  rw [sub_zero] at h₂

  -- To read off the new long binding, use the slope one more time.
  have hr : Around x (δ 1) x := by unfold Around; rw [sub_self]; trop
  have hγ := (slope hr hz ⟨hd.ne', hm.trans hsmall⟩ hd').2.2
  rw [hx₃, he, h0, snd_pair, snd_pair, usnd_zero, usnd_zero,
      sec, sec, zero_sub, neg_neg, div_self hd.ne', sub_zero] at hγ
  exact ⟨z, k, ⟨hx.follow hz.move tiny_nat, by trop [hγ, hd],
      by trop [hγ, hd, hs], by rw [h₂]; trop⟩,
    h₁, h₂, (hx.countS_zero _).mp h₃⟩

/-! ## Shift the mixed stiffness to its target -/

private theorem target_exists {x : Ul Dial} (hx : Stable x) :
    ∃ U, U ≍' δ (-Exp.χ) ∧ P x * U³ = H₀ := by
  obtain ⟨U, hc⟩ := cubeRoot (div_neg_of_pos_of_neg Hpos hx.P_neg)
  have h : U³ ≍' (δ (-Exp.χ))³ := by grade tiny [hc, H_unit, hx.P_unit]
  exact ⟨U, by trop [h], by rw [hc, mul_div_cancel₀ _ hx.P_neg.ne]⟩

private theorem target_solve :
    ∃ z k, Primed z ∧ a⟦z⟧ = 0 ∧ phS z = turns k := by
  obtain ⟨x, k, hx, hx₁, hx₂, hx₃⟩ := short_solve
  obtain ⟨U, hU, hc⟩ := target_exists hx
  let f := shortSystem x (turns k) (matchG U)
  have step {z} (hz : Around x (δ 4) z) : Step (δ 4) x z :=
    ⟨hz.move, by grade tiny []⟩
  have slope : SlopeId x (δ 4) f := by
    refine short_slope _ _ hx.toInitial (by grade tiny []) ?_
    intro z z' ha d hm hd
    exact (hx.next (step ha)).match_change hU ⟨hm, hd.le.mono bot_le⟩
  have hi : Internal f := short_internal _ _ _ (matchG_internal U)
  have hr : un (f x) ≺' δ 4 := by
    pgrade tiny [hx₁, hx₂, (hx.countS_zero _).mpr hx₃, hx.match_unit hU]
      unfolding [f, shortSystem, rows]
  obtain ⟨z, hz, he, _⟩ := slope.solve hi (hr.mono bot_le)
  obtain ⟨h₁, h₂, h₃⟩ := rows_zero he
  exact ⟨z, k, hx.prime hU hc (step hz) (sub_eq_zero.mp h₂), h₁, (hx.countS_zero _).mp h₃⟩

/-! ## Final winding and amplitude stiffness -/

section
variable {x z z' : Ul Dial} {r d : Ul ℝ}

private theorem late (hx : Primed x) (hr : r ≼' δ 12) (ha : Around x r z) :
    Primed z := hx.next ⟨ha.move, hr⟩

private theorem late_slopes (hx : Primed x) (hr : r ≼' δ 12)
    (ha : Around x r z) (ha' : Around x r z') (hm : Move d z z') (hd : d ≺ₙ r) (w u : Ul ℝ) :
    sec d (countS x w z) (countS x w z') ≈ₙ sec d β⟦z⟧ β⟦z'⟧ ∧
    sec d (countL x u z) (countL x u z') ≈ₙ sec d γ⟦z⟧ γ⟦z'⟧ := by
  have hz := late hx hr ha
  have hz' := late hx hr ha'
  exact ⟨hz.countS_slope hz'.toInitial ha hm hd (by grade tiny [hr]) _,
    hz.countL_slope hz'.toStable ha hm hd (by grade tiny [hr]) _⟩

omit [Context] in
private theorem dial_zero {a b c : Ul ℝ} :
    pair a (pair b c) = (0 : Ul Dial) → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro h
  pgrade [h]

end

private theorem long_solve :
    ∃ z k k', Primed z ∧ a⟦z⟧ = adjust z ∧ phS z = turns k ∧ phL z = turns k' := by
  obtain ⟨x, k, hx, hx₁, hx₂⟩ := target_solve
  obtain ⟨k', _, hgap⟩ := jump (phL x)
  let b := countS x (turns k)
  let l := countL x (turns k')
  let f (z : Ul Dial) := pair (a⟦z⟧ - adjust z + (b z - l z) / 4) (pair (b z) (l z))
  have hi : Internal f := by
    unfold f b l
    via_internal [(Gss_good near_ref).internal, adjust_internal,
      countS_internal x (turns k), countL_internal x (turns k')]
  have hr : δ 12 ≼' δ 12 := by grade tiny []
  have slope : SlopeId x (δ 12) f := by
    intro z z' ha ha' d hm hd
    have hz := late hx hr ha
    have hz' := late hx hr ha'
    have m : Mini d z z' := ⟨hm, hd.le.mono bot_le⟩
    simp only [f, b, l, fst_pair, snd_pair, sec_add, sec_sub, sec_div_const]
    grade [late_slopes hx hr ha ha' hm hd (turns k) (turns k'),
      hz.a_slope hz'.toInitial hm, hz.adjust_change m]
  have hb : b x = 0 := (hx.countS_zero _).mpr hx₂
  have hl : l x ≼' δ Exp.L' := by
    have hdist : phL x - turns k' ≼' 1 := by rw [← neg_sub]; trop [hgap]
    unfold l countL
    trop [hdist, hx.rateL]
  have hsmall : un (f x) ≺' δ 12 := by
    pgrade tiny [hx₁, hb, hl, hx.adjust_size] unfolding [f]
  obtain ⟨z, hz, he, _⟩ := slope.solve hi (hsmall.mono bot_le)
  obtain ⟨h₁, h₂, h₃⟩ := dial_zero he
  rw [h₂, h₃, sub_self, zero_div, add_zero, sub_eq_zero] at h₁
  exact ⟨z, k, k', late hx hr hz, h₁, (hx.countS_zero _).mp h₂, (hx.countL_zero _).mp h₃⟩

/-! ## Rational spin -/

omit [Context] in
private theorem rational_perturb {a b d : Ul ℝ} (hb : b ≠ 0) (hd : 0 < d) :
    ∃ p : Ul ℝ, |p| < d ∧ ∃ j : Ul ℚ, a + b * p = std (Rat.cast : ℚ → ℝ) j := by
  have hp : a < a + d * |b| := lt_add_of_pos_right _ (mul_pos hd (abs_pos.mpr hb))
  obtain ⟨j, hlo, hhi⟩ :
      ∃ j : Ul ℚ, a < std (Rat.cast : ℚ → ℝ) j ∧ std (Rat.cast : ℚ → ℝ) j < a + d * |b| := by
    transfer [hp]
    exact exists_rat_btwn
  refine ⟨(std (Rat.cast : ℚ → ℝ) j - a) / b, ?_, j, ?_⟩
  · rw [abs_div, abs_of_pos (sub_pos.mpr hlo), div_lt_iff₀ (abs_pos.mpr hb),
      sub_lt_iff_lt_add, add_comm]
    exact hhi
  · rw [mul_div_cancel₀ _ hb, add_sub_cancel]

structure Final (z : Ul Dial) : Prop extends Primed z where
  adjusted : a⟦z⟧ - adjust z ≼' δ 100
  short : ∃ k, phS z = turns k
  long : ∃ k, phL z = turns k
  rational : ∃ j : Ul ℚ, c.σ * spin τ⟦z⟧ = std (Rat.cast : ℚ → ℝ) j

private theorem final_exists : ∃ z, Final z := by
  obtain ⟨x, k, l, hx, hx₁, hx₂, hx₃⟩ := long_solve
  have hn : c.σ * Lu ≠ 0 := mul_ne_zero valid.σ_pos.ne' (by grade tiny [Lu_unit])
  obtain ⟨p, hp, j, hj⟩ := rational_perturb (a := c.σ * spin τ⟦x⟧) hn (c.s.pos 101)
  have hsmall : p ≺' δ 100 := by trop [tiny, hp, c.s.pos 101]
  let f (z : Ul Dial) :=
    pair (τ⟦z⟧ - (τ⟦x⟧ + p)) (pair (countS x (turns k) z) (countL x (turns l) z))
  have hi : Internal f := by
    unfold f
    via_internal [countS_internal x (turns k), countL_internal x (turns l)]
  have hr : δ 100 ≼' δ 12 := by grade tiny []
  have slope : SlopeId x (δ 100) f := by
    intro z z' ha ha' d hm hd
    simp only [f, fst_pair, snd_pair, sec_sub, sec_self, sub_zero]
    exact ⟨by grade [], late_slopes hx hr ha ha' hm hd (turns k) (turns l)⟩
  have hf : un (f x) ≺' δ 100 := by
    pgrade tiny [hsmall, (hx.countS_zero _).mpr hx₂, (hx.countL_zero _).mpr hx₃] unfolding [f]
  obtain ⟨z, ha, he, _⟩ := slope.solve hi (hf.mono bot_le)
  have hz := late hx hr ha
  obtain ⟨h₁, h₂, h₃⟩ := dial_zero he
  refine ⟨z, hz, ?_, ⟨k, (hx.countS_zero _).mp h₂⟩, ⟨l, (hx.countL_zero _).mp h₃⟩, j, ?_⟩
  · have had := hx.adjust_change ⟨ha.move, hr⟩
    have hs := hx.sec_bound hz.toInitial ha.move (Gss_good hx.here)
    rw [sec_shift (x := adjust x) (x' := adjust z) ha.move.ne,
      sec_shift (x := a⟦x⟧) (x' := a⟦z⟧) ha.move.ne]
    have hc : (⊥ : Gauge (Ul ℝ)) ≤ c.g := bot_le
    grade tiny [hx₁, hs.mono hc, had.le.mono hc]
  · rw [sub_eq_zero.mp h₁, ← hj]
    grade [] unfolding [spin]

/-- Fix the parameters hereafter. -/
@[no_expose] def setting : Ul Dial := final_exists.choose

theorem final : Final setting := final_exists.choose_spec

theorem Final.a_size {z : Ul Dial} (hz : Final z) : a⟦z⟧ ≼' δ Exp.n := by
  grade tiny [hz.adjusted, hz.adjust_size]

theorem Final.mode {z : Ul Dial} (hz : Final z) :
    D z / N z + P z * (amp z)² ≼' δ 8 := by
  have he : D z / N z + P z * (amp z)² = (a⟦z⟧ - adjust z) / N z := by
    grade tiny [hz.N_unit] unfolding [D, adjust]
  rw [he]
  grade tiny [hz.N_unit, hz.adjusted]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
