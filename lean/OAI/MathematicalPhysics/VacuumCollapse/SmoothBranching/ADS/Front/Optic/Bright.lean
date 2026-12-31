module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic
public import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Bookkeeping for the early front

This file supplies the size and time parameters used in early geometry:
see ADS Y setup.

We use height `WGeo.Ray.height` to control linearized flows
(in both directions) during this epoch. Geometry estimates can
typically afford a fixed power of this; we will use a few widely
spaced such bounds `bill i`. These powers will **still** be small
compared to the angular budgets in use, and the support thickness
`rho` in launch coordinates will be very small by this standard.

Ray times in this calculation are always **line times**, in the
metric on the long circle (pulled back of course).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

open Ultra Years WGeo
open scoped Real

@[expose] public section
noncomputable section

/-- Maximal spatial jet order used in our symbolic bounds.
We keep this abstract to avoid reduction of large recurrences. -/
def K : ℕ := Classical.choose (show ∃ k, k = (65536 : ℕ) from ⟨_, rfl⟩)

lemma K_eq : K = 65536 := Classical.choose_spec (show ∃ k, k = (65536 : ℕ) from ⟨_, rfl⟩)

variable [Request] [Design]

/-- Bookkeeping milestones. -/
def bill [Moment] (i : ℕ) := Ray.height ^ ((1000000 : ℕ)^i)

section
variable [Moment] [Tempo]

/-- Slightly widen `Day`, for use in stability arguments. -/
def Lit (t : ℝ) : Prop :=
  -(5 / 4) ≤ t ∧ sigma * t ≤ 9 / 2 * chi * Real.log N

/-- Internal package of scale inequalities. -/
class Bright : Prop where
  big : 10000000000000000000 ≤ Ray.height
  gap : bill 16 ≤ nu
  offset : 0 < A ∧ A * nu ^ 1000000000 ≤ 1
  jet : ((K + 2).factorial : ℝ) ≤ Ray.height
  slow : 0 < sigma ∧ sigma ≤ 1 / 1000
  period : 2 ≤ chi * Real.log N
  cover : 5 * chi * Real.log N ≤ sigma * Yard.span
  count : 5 * chi * Real.log N ≤ sigma * Ray.height

end

end
end

noncomputable section
open scoped Ultra.Auction
variable [Request] [Design] [Scene] [Sparse]

attribute [local price_def] alpha chi N Ray.height tau nu A

private lemma gap : Ev (bill 16 ≤ nu) := by
  unfold bill
  price []

public theorem height_huge (r : ℝ) : Ev (r ≤ Ray.height) := by
  price []

variable [Pace] [PaceOK]

public theorem ev_bright : Ev Bright := by
  have offset : Ev (A * nu ^ 1000000000 ≤ 1) := by price []
  have period : Ev (2 ≤ chi * Real.log N) := by price []
  obtain ⟨_, q⟩ := PaceOK.speed
  have slow : Ev (0 < sigma ∧ sigma ≤ 1 / 1000) := by price [q]
  have cover : Ev (5 * chi * Real.log N ≤ sigma * Yard.span) := by unfold Yard.span; price [q]
  have count : Ev (5 * chi * Real.log N ≤ sigma * Ray.height) := by price [q]
  filter_upwards [height_huge 10000000000000000000, gap, offset, height_huge (K+2).factorial,
    slow, period, cover, count] with i hb hg ha hj hs hp hc ht
  exact ⟨hb, hg, ⟨A_pos, ha⟩, hj, hs, hp, hc, ht⟩

end

/-! ### Automation for the milestones -/

public section
namespace Toll

lemma charge3 (x : V 3) : ‖x‖ ≤ rad x ∧ rad x ≤ 2 * ‖x‖ :=
  ⟨norm_le_rad x, (rad_le x).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _))⟩

lemma charge4 (x : V 4) : ‖x‖ ≤ rad x ∧ rad x ≤ 2 * ‖x‖ :=
  ⟨norm_le_rad x, (rad_le x).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _))⟩

lemma order0 (x : ℝ) : x ^ K = x ^ 65536 := by rw [K_eq]
lemma order1 (x : ℝ) : x ^ (K + 1) = x ^ 65537 := by rw [K_eq]
lemma order2 (x : ℝ) : x ^ (K + 2) = x ^ 65538 := by rw [K_eq]

variable [Request] [Design] [Moment]

lemma milestone (i n : ℕ) (e : 1000000^i = n) : bill i = Ray.height ^ n := by
  rw [← e]; rfl
lemma film : rho = nu⁻¹ := rfl

variable [Tempo] [Bright]

lemma factorial (j : ℕ) (h : j ≤ K+2) :
    0 < (j.factorial : ℝ) ∧ (j.factorial : ℝ) ≤ Ray.height :=
  ⟨Nat.cast_pos.mpr (Nat.factorial_pos j),
    (Nat.cast_le.mpr (Nat.factorial_le h)).trans Bright.jet⟩

end Toll
end

meta section

open Lean Meta Elab Tactic

namespace Toll

public def hook : Tropic.Hook := fun e => do
  if e.isAppOfArity ``jnorm 9 then
    return #[mkAppN (mkConst ``jnorm_nonneg e.getAppFn.constLevels!) e.getAppArgs]
  match_expr e with
  | Ray.height _ _ _ =>
    return #[← mkAppOptM ``Bright.big (.replicate 5 none)]
  | nu _ _ _ => return #[← mkAppOptM ``Bright.gap (.replicate 5 none)]
  | A _ _ _ => return #[← mkAppOptM ``Bright.offset (.replicate 5 none)]
  | bill _ _ _ i =>
    if let some i := i.nat? then
      if i ≤ 100 then
        let n := toExpr (1000000^i : Nat)
        return #[← mkAppM ``milestone #[toExpr i, n, ← mkEqRefl n]]
  | rho _ _ _ => return #[← mkAppOptM ``film (.replicate 3 none)]
  | rad n x =>
    match n.nat? with
    | some 3 => return #[← mkAppM ``charge3 #[x]]
    | some 4 => return #[← mkAppM ``charge4 #[x]]
    | _ => return #[← mkAppM ``rad_nonneg #[x]]
  | HPow.hPow a _ _ _ x y =>
    if a.isConstOf ``Real then
      if y.isConstOf ``K then return #[← mkAppM ``order0 #[x]]
      if y.isAppOfArity ``HAdd.hAdd 6 && (y.getArg! 4).isConstOf ``K then
        match y.appArg!.nat? with
        | some 1 => return #[← mkAppM ``order1 #[x]]
        | some 2 => return #[← mkAppM ``order2 #[x]]
        | _ => pure ()
  | _ => pure ()
  return #[]

end Toll

/-- `tropic` with the optical milestones charged. Uses
`Ray.height`, `bill i` (literal index), `nu`, `rho`, `A`.
Also uses norm-vs-radius comparison on seeing `rad`,
nonnegativity of `jnorm`, and the literal jet order
in exponents (through +2).
-/
scoped elab &"toll" "[" hs:term,* "]" : tactic =>
  Tropic.evalWith Toll.hook hs.getElems

end

/-! ### Mark times -/

public section
open scoped RealArith

open WGeo.Ray (EarlyMark)
open WGeo.Yard (time)

lemma time_zero : time 0 = 0 := by simp [time]

lemma time_mono : Monotone time := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) Real.pi_pos.le

lemma time_succ (j : ℤ) : time (j+1) = time j + π := by
  simp [time, add_mul]

lemma sin_gap (t : ℝ) (j : ℤ) : |Real.sin (t - time j)| = |Real.sin t| := by
  rw [time, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

lemma sin_floor {x : ℝ} (h : |x| ≤ 2) : |x| ≤ 3 * |Real.sin x| := by
  have he : |Real.sin x| = |Real.sin (|x|)| :=
    (le_total 0 x).elim (fun hx => by rw [abs_of_nonneg hx])
      fun hx => by rw [abs_of_nonpos hx, Real.sin_neg, abs_neg]
  rw [he]
  have h₀ := abs_nonneg x
  have h₁ := (Real.sin_ge_sub_cube h₀).trans (le_abs_self _)
  have h₂ := pow_le_pow_left₀ h₀ h 2
  rarith [h₁, h₂ * h₀]

lemma gap_floor {t : ℝ} {j : ℤ} (h : |t - time j| ≤ 2) :
    |t - time j| ≤ 3 * |Real.sin t| := by rw [← sin_gap t j]; exact sin_floor h

private lemma exists_mark {t : ℝ} (ht : -(5 / 4) ≤ t) :
    ∃ j, 0 ≤ j ∧ |t - time j| ≤ π / 2 := by
  let j := round (t / π)
  have hg : |t - time j| ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_right (abs_sub_round (t / π)) Real.pi_pos.le
    rw [← abs_of_pos Real.pi_pos] at this
    rw [← abs_mul, abs_of_pos Real.pi_pos, sub_mul,
      div_mul_cancel₀ _ Real.pi_pos.ne', one_div_mul_eq_div] at this
    exact this
  refine ⟨j, ?_, hg⟩
  by_contra! h
  have hn := time_mono (show j ≤ -1 by omega)
  have hm : time (-1) = -π := by simp [time]
  rarith [Real.pi_gt_three, (abs_le.mp hg).2, ht, hn, hm]

variable [Request] [Design] [Moment] [Tempo] [Bright] {t s : ℝ} {i j : ℤ}

lemma early_zero : EarlyMark 0 := by
  refine ⟨le_rfl, ?_⟩
  rw [time_zero, mul_zero]
  rarith [Bright.period]

lemma early_down (hj : EarlyMark j) (hi : 0 ≤ i) (h : i ≤ j) : EarlyMark i :=
  ⟨hi, (mul_le_mul_of_nonneg_left (time_mono h) Bright.slow.1.le).trans hj.2⟩

omit [Bright] in
lemma early_nonneg (hj : EarlyMark j) : 0 ≤ time j :=
  time_zero ▸ time_mono hj.1

lemma early_span (hj : EarlyMark j) : |time j| ≤ Yard.span :=
  (abs_of_nonneg (early_nonneg hj)).le.trans <|
    le_of_mul_le_mul_left (hj.2.trans Bright.cover) Bright.slow.1

lemma early_count (hj : EarlyMark j) : (j : ℝ) ≤ Ray.height :=
  (le_mul_of_one_le_right (Int.cast_nonneg hj.1)
    (by rarith [Real.pi_gt_three] : 1 ≤ π)).trans
      (le_of_mul_le_mul_left (hj.2.trans Bright.count) Bright.slow.1)

lemma Lit.nearest (ht : Lit t) :
    ∃ j, EarlyMark j ∧ |t - time j| ≤ π / 2 := by
  obtain ⟨j, j0, hg⟩ := exists_mark ht.1
  refine ⟨j, ⟨j0, ?_⟩, hg⟩
  have h : time j ≤ t + 2 := by rarith [(abs_le.mp hg).1, Real.pi_le_four]
  rarith [h * Bright.slow.1.le, ht.2, Bright.slow.2, Bright.period]

lemma Day.light_of_le (ht : Day t) (ha : -(5/4) ≤ s) (h : s ≤ t + 2) :
    Lit s :=
  ⟨ha, by rarith [h * Bright.slow.1.le, ht.2, Bright.slow.2, Bright.period]⟩

lemma Day.light_near (ht : Day t) (h : |s - t| ≤ 1 / 4) : Lit s :=
  ht.light_of_le (by rarith [ht.1, (abs_le.mp h).1]) (by rarith [(abs_le.mp h).2])

lemma Day.light (ht : Day t) : Lit t :=
  ht.light_near (by rw [sub_self, abs_zero]; norm_num)

lemma day_short (h : |t| ≤ 1) : Day t :=
  ⟨(abs_le.mp h).1, by rarith [(abs_le.mp h).2 * Bright.slow.1.le,
    Bright.slow.2, Bright.period]⟩

lemma solar_shift (h : t ≤ s + 2) :
    Real.exp (-(sigma * s)) ≤ 2 * Real.exp (-(sigma * t)) := by
  have h' : -(sigma*s) ≤ 1/4 + -(sigma*t) := by rarith [h * Bright.slow.1.le, Bright.slow.2]
  refine (Real.exp_le_exp.mpr h').trans ?_
  rw [Real.exp_add]
  gcongr
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
