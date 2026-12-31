module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action.Reduce
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The three tuning parameters

To adjust the two windings and the spin, we solve a few systems of
three equations. We arrange them with the identity as leading secant
map on an appropriate monad. This implements the implicit-function and
rounding arguments of the paper directly on the ultrapower.

Here: elementary solution tool and the first two slopes from the
reduced half-action.
Then we set up the winding equations and their slopes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action

open Ul
open scoped Gauge Pair Close

section
variable [World]

/-! ## Tools for the secants -/

/-- Increment scaled by a (typically small) step size. -/
def sec (d x x' : Ul ℝ) := (x' - x) / d

section
variable {d x x' y y' : Ul ℝ}

theorem sec_id (hd : d ≠ 0) : sec d x x' * d = x' - x := div_mul_cancel₀ _ hd

theorem sec_shift (hd : d ≠ 0) : x' = x + sec d x x' * d := by rw [sec_id hd, add_sub_cancel]

theorem sec_self : sec d x x = 0 := by rw [sec, sub_self, zero_div]

theorem sec_neg : sec d (-x) (-x') = -sec d x x' := by
  rw [sec, sec, ← neg_div, neg_sub_neg, neg_sub]

theorem sec_add : sec d (x + y) (x' + y') = sec d x x' + sec d y y' := by
  rw [sec, add_sub_add_comm, add_div]
  rfl

theorem sec_sub : sec d (x - y) (x' - y') = sec d x x' - sec d y y' := by
  rw [sec, sub_sub_sub_comm, sub_div]
  rfl

theorem sec_mul :
    sec d (x * y) (x' * y') = sec d x x' * y' + x * sec d y y' := by
  unfold sec
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
    sub_mul, mul_sub, sub_add_sub_cancel]

theorem sec_const : sec d (x * y) (x * y') = x * sec d y y' := by
  rw [sec_mul, sec_self, zero_mul, zero_add]

theorem sec_sq : sec d (x²) (x'²) = sec d x x' * (x + x') := by
  rw [sq, sq, sec_mul, mul_add, mul_comm x, add_comm]

theorem sec_inv (hx : x ≠ 0) (hx' : x' ≠ 0) :
    sec d x⁻¹ x'⁻¹ = -(sec d x x') / (x * x') := by
  unfold sec
  rw [inv_sub_inv hx' hx, ← neg_div, neg_sub, mul_comm x', div_right_comm]

theorem sec_div (hy : y ≠ 0) (hy' : y' ≠ 0) :
    sec d (x / y) (x' / y') = sec d x x' / y' - x * (sec d y y' / (y * y')) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, sec_mul, sec_inv hy hy',
    neg_div, mul_neg, ← sub_eq_add_neg, ← div_eq_mul_inv]

theorem sec_div_const : sec d (x / y) (x' / y) = sec d x x' / y := by
  rw [sec, ← sub_div, div_right_comm]
  rfl

end

/-! ## The solution step -/

omit [World] in
private theorem ball_zero {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (f : E → E) (x : E)
    (h : ∀ y z, ‖y - x‖ ≤ 2 * ‖f x‖ → ‖z - x‖ ≤ 2 * ‖f x‖ →
      ‖(z - f z) - (y - f y)‖ ≤ (1 / 2) * ‖z - y‖) :
    ∃ y, ‖y - x‖ ≤ 2 * ‖f x‖ ∧ f y = 0 := by
  let g (y : E) := y - f y
  let B := Metric.closedBall x (2 * ‖f x‖)
  have hx : x ∈ B := Metric.mem_closedBall_self (by positivity)
  have hc : ∀ y ∈ B, ∀ z ∈ B, dist (g y) (g z) ≤ (1 / 2) * dist y z := by
    simp only [B, Metric.mem_closedBall, dist_eq_norm]
    exact fun y hy z hz => h z y hz hy
  have hp : Set.MapsTo g B B := by
    intro y hy
    have hl := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), one_mul] at hl
    have h0 : dist (g x) x ≤ ‖f x‖ := by
      unfold g
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact Metric.mem_closedBall.mpr ((dist_triangle _ (g x) _).trans (by
      rw [two_mul]; exact add_le_add ((hc y hy x hx).trans hl) h0))
  let k : NNReal := ⟨1 / 2, by positivity⟩
  have hm : ContractingWith k (Set.MapsTo.restrict g B B hp) :=
    ⟨show (1 : ℝ) / 2 < 1 by norm_num,
     LipschitzWith.of_dist_le_mul (fun y z => hc y y.property z z.property)⟩
  obtain ⟨y, hy, he, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hp hm hx (edist_ne_top _ _)
  exact ⟨y, (dist_eq_norm y x) ▸ Metric.mem_closedBall.mp hy, sub_eq_self.mp he⟩

/-- Tuning parameters: relative-spin offset, short binding, long binding. -/
abbrev Dial := ℝ × Pair

scoped notation:max "τ⟦" z "⟧" => Ul.fst (z : Ul Dial)
scoped notation:max "β⟦" z "⟧" => Ul.fst (Ul.snd (z : Ul Dial))
scoped notation:max "γ⟦" z "⟧" => Ul.snd (Ul.snd (z : Ul Dial))

/-- Monad at scale `r`, centered at `x`. -/
def Around (x : Ul Dial) (r : Ul ℝ) (z : Ul Dial) : Prop := un (z - x) ≺ₙ r

/-- An increment naturally bounded by the nonzero step size. -/
structure Move (d : Ul ℝ) (z z' : Ul Dial) : Prop where
  ne : d ≠ 0
  bound : un (z' - z) ≼ₙ d

section
variable {d r : Ul ℝ} {x z z' : Ul Dial}

theorem Around.diff (hz : Around x r z) (hz' : Around x r z') :
    un (z' - z) ≺ₙ r :=
  Gauge.LT.ntrans hz' (Gauge.LT.nsymm hz)

theorem Around.move (hz : Around x r z) : Move r x z := by
  unfold Around at hz
  exact ⟨by trop [hz], hz.le⟩

theorem Move.tau (h : Move d z z') : sec d τ⟦z⟧ τ⟦z'⟧ ≼ₙ 1 := by
  unfold sec
  trop [h.bound.nfst.nreal]

theorem Move.beta (h : Move d z z') : sec d β⟦z⟧ β⟦z'⟧ ≼ₙ 1 := by
  unfold sec
  trop [h.bound.nsnd.nfst.nreal]

theorem Move.gamma (h : Move d z z') : sec d γ⟦z⟧ γ⟦z'⟧ ≼ₙ 1 := by
  unfold sec
  trop [h.bound.nsnd.nsnd.nreal]

/-- Identity plus a map with infinitesimal Lipschitz bound. -/
def SlopeId (x : Ul Dial) (r : Ul ℝ) (f : Ul Dial → Ul Dial) : Prop :=
  ∀ {z z' : Ul Dial}, Around x r z → Around x r z' →
    ∀ {d}, Move d z z' → d ≺ₙ r →
      sec d τ⟦f z⟧ τ⟦f z'⟧ ≈ₙ sec d τ⟦z⟧ τ⟦z'⟧ ∧
      sec d β⟦f z⟧ β⟦f z'⟧ ≈ₙ sec d β⟦z⟧ β⟦z'⟧ ∧
      sec d γ⟦f z⟧ γ⟦f z'⟧ ≈ₙ sec d γ⟦z⟧ γ⟦z'⟧

private theorem undo_sec {a a' b b' : Ul ℝ} (hd : d ≠ 0)
    (h : sec d a a' ≈ₙ sec d b b') :
    un (b' - a' - (b - a)) ≺ₙ d := by
  rw [sec, sec, ← sub_div] at h
  rw [sub_sub_sub_comm, ← neg_sub (a'-a)]
  trop [h, hd]

variable {f : Ul Dial → Ul Dial}

private theorem SlopeId.contract (h : SlopeId x r f)
    (hz : Around x r z) (hz' : Around x r z') (hm : Move d z z') (hd : d ≺ₙ r) :
    un (z' - f z' - (z - f z)) ≺ₙ d := by
  obtain ⟨ha, hb, hc⟩ := h hz hz' hm hd
  simp only [split_lt, ufst_sub, usnd_sub]
  exact ⟨undo_sec hm.ne ha, undo_sec hm.ne hb, undo_sec hm.ne hc⟩

private theorem SlopeId.half (h : SlopeId x r f)
    (hz : Around x r z) (hz' : Around x r z') :
    un (z' - f z' - (z - f z)) ≤ 1 / 2 * un (z' - z) := by
  by_cases he : z' = z
  · rw [he, sub_self, sub_self, un_zero, mul_zero]
  have hn : un (z' - z) ≠ 0 := by
    transfer [he]
    exact fun h => norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  trop [h.contract hz hz' ⟨hn, by trop⟩ (hz.diff hz')]

/-- Solve on the monad by contracting on a ball of radius twice the residual. -/
theorem SlopeId.solve (h : SlopeId x r f) (hi : Internal f) (hf : un (f x) ≺ₙ r) :
    ∃ y, Around x r y ∧ f y = 0 ∧ un (y - x) ≼ₙ un (f x) := by
  have hb (z) (hz : un (z - x) ≤ 2 * un (f x)) : Around x r z := by
    unfold Around
    trop [hf, hz]
  have hc (z z') (hz : un (z - x) ≤ 2 * un (f x)) (hz' : un (z' - x) ≤ 2 * un (f x)) :=
    h.half (hb z hz) (hb z' hz')
  obtain ⟨y, hy, he⟩ : ∃ y, un (y - x) ≤ 2 * un (f x) ∧ f y = 0 := by
    obtain ⟨f, rfl⟩ := hi
    transfer [hc]
    exact ball_zero _ _
  exact ⟨y, hb y hy, he, by trop [hy]⟩

end

/-! ## First slopes -/

@[ultra] def anchor (z : Ul Dial) : Ul Window :=
  pair τ⟦z⟧ (pair (pair 0 β⟦z⟧) (pair 0 γ⟦z⟧))

def origin : Ul Dial := pair 2 (pair 4 0)

/-- First monad, centered at (2,4,0). -/
structure Initial (z : Ul Dial) : Prop where
  near : Around origin 1 z

variable {z z' : Ul Dial} {d : Ul ℝ}

theorem origin_initial : Initial origin := ⟨Gauge.LT.nrefl⟩

namespace Initial

theorem here (hz : Initial z) : Near (anchor z) := by
  pgrade [hz.near] unfolding [Around, Near, anchor, origin, q0]

theorem beta_close (hz : Initial z) : β⟦z⟧ ≈ₙ 4 := by
  pgrade [hz.near] unfolding [Around, origin]

theorem follow (hz : Initial z) (hm : Move d z z') (hd : d ≺ₙ 1) : Initial z' :=
  ⟨(hm.bound.trans_lt hd).ntrans hz.near⟩

variable (hz : Initial z) (hz' : Initial z') (hm : Move d z z')
include hz hz'

private theorem close : anchor z' ≈⟦⊥⟧ anchor z :=
  Gauge.LT.ntrans hz'.here (Gauge.LT.nsymm hz.here)

include hm

variable {f : Ul Window → Ul ℝ}

private def step (d : Ul ℝ) (z z' : Ul Dial) : Ul Window :=
  anchor (pair (sec d τ⟦z⟧ τ⟦z'⟧) (pair (sec d β⟦z⟧ β⟦z'⟧) (sec d γ⟦z⟧ γ⟦z'⟧)))

omit hz hz' in
private theorem step_bound : un (step d z z') ≼ₙ 1 := by
  pgrade [hm.tau, hm.beta, hm.gamma] unfolding [step, anchor]

private theorem sec_ud (hf : Good ⊥ ⊤ f (anchor z) 1) :
    sec d (f (anchor z)) (f (anchor z')) ≈ₙ ud f (anchor z) (step d z z') := by
  have hs : anchor z' - anchor z = d • step d z z' := by
    simp only [step, anchor, fst_pair, snd_pair]
    simp only [upair_eq, ufst_sub, usnd_sub,
      ufst_smul, usnd_smul, fst_pair, snd_pair, smul_eq_mul]
    simp only [sub_self, mul_zero, sec, mul_div_cancel₀ _ hm.ne, and_self]
  have hb : un (anchor z' - anchor z) ≼ₙ d := by
    rw [hs]
    trop [step_bound hm]
  have ht := hf.taylor_one le_top (hz.close hz')
  rw [add_sub_cancel, ← sub_sub] at ht
  have he : ud f (anchor z) (anchor z' - anchor z) = d * ud f (anchor z) (step d z z') := by
    rw [hs, ud_smul_input, smul_eq_mul]
  rw [he] at ht
  rw [sec, div_sub' hm.ne]
  trop [ht, hz.close hz', hb]

@[elab_without_expected_type] theorem sec_bound (hf : Good ⊥ ⊤ f (anchor z) 1) :
    sec d (f (anchor z)) (f (anchor z')) ≼ₙ 1 := by
  grade [hz.sec_ud hz' hm hf, value (du hf (step_bound hm))]

end Initial

scoped notation:max "a⟦" z "⟧" => Gss (anchor z)
scoped notation:max "g⟦" z "⟧" => Gsu (anchor z)
scoped notation:max "k⟦" z "⟧" => Gsm (anchor z)
scoped notation:max "v⟦" z "⟧" => Glu (anchor z)
scoped notation:max "h⟦" z "⟧" => Gssu (anchor z)

namespace Initial

variable [Context] (hz : Initial z) (hz' : Initial z') (hm : Move d z z')
include hz hz' hm

theorem a_slope :
    sec d a⟦z⟧ a⟦z'⟧ ≈ₙ
      sec d τ⟦z⟧ τ⟦z'⟧ - (sec d β⟦z⟧ β⟦z'⟧ - sec d γ⟦z⟧ γ⟦z'⟧) / 4 := by
  pgrade [hz.sec_ud hz' hm (Gss_good hz.here), Gss_slope hz.here (step_bound hm)]
    unfolding [linR, linD, step, anchor]

theorem g_slope :
    sec d g⟦z⟧ g⟦z'⟧ ≈ₙ
      -sec d τ⟦z⟧ τ⟦z'⟧ / 4 + (sec d β⟦z⟧ β⟦z'⟧ - sec d γ⟦z⟧ γ⟦z'⟧) / 8 := by
  pgrade [hz.sec_ud hz' hm (Gsu_good hz.here), Gsu_slope hz.here (step_bound hm)]
    unfolding [linR, linD, step, anchor]

end Initial

end

/-!
# The winding equations

Winding phases, measured here in radians; `rate` is the principal
binding slope. We give slope estimates on patches of small enough
radius (`d`, or any bound for `d`, should be small compared to the
binding). Later divided by `rate` to use with `SlopeId`.

We also give sizes of the rates themselves, and their secant bounds,
as needed for the tuning coefficients.
-/

variable [World] [Context]

/-- Stable configuration for computing long windings. -/
structure Stable (z : Ul Dial) : Prop extends Initial z where
  gamma_pos : 0 < γ⟦z⟧
  gamma : γ⟦z⟧ ≍' δ Exp.L
  g_small : g⟦z⟧ ≺' δ 1

@[ultra] def rate (b : Ul ℝ) := Lj * dw (Lj * b)

def phase (b p : Ul ℝ) :=
  2 * (c.Wj c.base + Lf / Lj * p) + c.wind (Lj * b)

def phS (z : Ul Dial) := phase β⟦z⟧ (Gl (anchor z))
def phL (z : Ul Dial) := phase γ⟦z⟧ (Gm (anchor z))

variable {z z' : Ul Dial} {d : Ul ℝ}

omit [Context] in
theorem Initial.beta_pos (hz : Initial z) : 0 < β⟦z⟧ := by trop [hz.beta_close]

theorem Initial.beta (hz : Initial z) : β⟦z⟧ ≍' 1 := by trop [hz.beta_close]

/-- Steps used around stable parameters. -/
structure Step (d : Ul ℝ) (z z' : Ul Dial) : Prop extends Move d z z' where
  size : d ≼' δ 4

theorem Step.small (m : Step d z z') : d ≺ₙ 1 :=
  (m.size.trans_lt (by grade tiny [])).mono bot_le

theorem Initial.next (hz : Initial z) (m : Step d z z') : Initial z' :=
  hz.follow m.toMove m.small

theorem Stable.next (hz : Stable z) (m : Step d z z') : Stable z' := by
  have hz' := hz.toInitial.next m
  have hc := m.bound.nsnd.nsnd.nreal.mono (show ⊥ ≤ c.g from bot_le)
  have hs := hz.toInitial.sec_bound hz' m.toMove (Gsu_good hz.here)
  have hg : g⟦z'⟧ ≺' δ 1 := by
    grade tiny [hz.g_small, m.size, hs.mono (show ⊥ ≤ c.g from bot_le),
      sec_shift (x := g⟦z⟧) (x' := g⟦z'⟧) m.ne]
  have hb : γ⟦z'⟧ - γ⟦z⟧ ≺' γ⟦z⟧ := hc.trans_lt (by grade tiny [m.size, hz.gamma])
  exact ⟨hz', by trop [hb, hz.gamma_pos], by trop [hb, hz.gamma], hg⟩

section

variable {b b' : Ul ℝ} (hp : 0 < b) (hb : b ≼' 1)

include hb in
private theorem bind_small : Lj * b ≺' 1 := by grade tiny [Lj_unit, hb]

include hp hb

private theorem rate_pos : 0 < rate b :=
  mul_pos Lj_pos (dw_pos (mul_pos Lj_pos hp) (bind_small hb))

private theorem rate_size :
    (rate b)² ≍' (Lj⁻¹)³ / (b ^ 5) := by
  have h := dw_rel (mul_pos Lj_pos hp) (bind_small hb)
  unfold rate
  trop [h, hp, Lj_pos]

private theorem rate_diff (h : b' - b ≺' b) :
    rate b' - rate b ≼' rate b / b * (b' - b) := by
  have hd : Lj * b' - Lj * b ≺' Lj * b := by
    rw [← mul_sub]
    trop [Lj_pos, h]
  have hs := dw_diff (mul_pos Lj_pos hp) (bind_small hb) hd
  rw [← mul_sub] at hs
  rw [rate, rate, ← mul_sub]
  trop [hs]

private theorem wind_diff (h : b' - b ≺' b) :
    c.wind (Lj * b') - c.wind (Lj * b) - rate b * (b' - b) ≼' rate b / b * (b' - b)² := by
  have hd : Lj * b' - Lj * b ≺' Lj * b := by
    rw [← mul_sub]
    trop [Lj_pos, h]
  have hs := wind_rem (mul_pos Lj_pos hp) (bind_small hb) hd
  rw [← mul_sub, ← mul_assoc, mul_comm _ Lj, ← sub_sub] at hs
  unfold rate
  trop [hs]

private theorem rate_sec (hΔ : b' - b ≼' d) (hd : d ≺' b) :
    sec d (rate b) (rate b') ≼' rate b / b := by
  rw [sec]
  trop [hΔ, rate_diff hp hb (hΔ.trans_lt hd)]

private theorem phase_sec {v v' a : Ul ℝ} (hΔ : b' - b ≼' d) (hd : d ≺' b)
    (hv : sec d v v' ≼ₙ 1) (ha : a - b ≺' b) :
    sec d (phase b v) (phase b' v') / rate a ≈ₙ sec d b b' := by
  -- The two rates are close, both very large.
  have hre : rate a - rate b ≺' rate b := by trop [rate_diff hp hb ha, ha, rate_pos hp hb]
  have hval : Lf / Lj ≺' rate b := by trop [rate_size hp hb, hp, hb, units, tiny]
  have hw :
      sec d (c.wind (Lj * b)) (c.wind (Lj * b')) - rate b * sec d b b' ≺' rate b := by
    rw [sec, sec, ← mul_div_assoc, ← sub_div]
    trop [wind_diff hp hb (hΔ.trans_lt hd), hΔ, hd, rate_pos hp hb]
  unfold phase
  rw [sec_add, sec_const, sec_add, sec_self, zero_add, sec_const,
    div_sub' (show rate a ≠ 0 by trop [hre]),
    show rate a * sec d b b' = rate b * sec d b b' + (rate a - rate b) * sec d b b' by
      rw [← add_mul, add_sub_cancel],
    ← sub_sub, add_sub_assoc]
  have hs : sec d b b' ≼' 1 := by rw [sec]; trop [hΔ]
  trop [hw, hs, hre, hval, hv]

end

/-- Phase residuals, rescaled by rates at a center point. -/
def countS (x : Ul Dial) (w : Ul ℝ) (z : Ul Dial) :=
  (phS z - w) / rate β⟦x⟧

def countL (x : Ul Dial) (w : Ul ℝ) (z : Ul Dial) :=
  (phL z - w) / rate γ⟦x⟧

namespace Initial

theorem rateS_pos (hz : Initial z) : 0 < rate β⟦z⟧ := rate_pos hz.beta_pos hz.beta.1

theorem rateS (hz : Initial z) : rate β⟦z⟧ ≍' δ (-Exp.L) := by
  trop [rate_size hz.beta_pos hz.beta.1, hz.beta, Lj_unit]

theorem rateS_sec (hz : Initial z) (m : Step d z z') :
    sec d (rate β⟦z⟧) (rate β⟦z'⟧) ≼' δ (-Exp.L) :=
  (rate_sec hz.beta_pos hz.beta.1 (m.bound.nsnd.nfst.nreal.mono bot_le)
    (by grade tiny [hz.beta, m.size])).trans (by grade tiny [hz.beta, hz.rateS])

theorem countS_zero (hx : Initial z) (w : Ul ℝ) :
    countS z w z' = 0 ↔ phS z' = w := by
  rw [countS, div_eq_zero_iff, or_iff_left hx.rateS_pos.ne', sub_eq_zero]

theorem countS_slope {x : Ul Dial} {r : Ul ℝ}
    (hz : Initial z) (hz' : Initial z') (ha : Around x r z)
    (m : Move d z z') (hd : d ≺ₙ r) (hr : r ≺' 1) (w : Ul ℝ) :
    sec d (countS x w z) (countS x w z') ≈ₙ sec d β⟦z⟧ β⟦z'⟧ := by
  unfold countS phS
  rw [sec_div_const, sec_sub, sec_self, sub_zero]
  have hb : r ≺' β⟦z⟧ := hr.trans_le hz.beta.2
  exact phase_sec hz.beta_pos hz.beta.1 (m.bound.nsnd.nfst.nreal.mono bot_le)
    ((hd.le.mono bot_le).trans_lt hb)
    (hz.sec_bound hz' m (Gl_good hz.here))
    ((ha.move.bound.nsymm.nsnd.nfst.nreal.mono bot_le).trans_lt hb)

end Initial

namespace Stable

theorem gamma_le (hz : Stable z) : γ⟦z⟧ ≼' 1 := by grade tiny [hz.gamma]

theorem rateL_pos (hz : Stable z) : 0 < rate γ⟦z⟧ := rate_pos hz.gamma_pos hz.gamma_le

theorem rateL (hz : Stable z) : rate γ⟦z⟧ ≍' δ (-Exp.L') := by
  trop [rate_size hz.gamma_pos hz.gamma_le, hz.gamma, Lj_unit]

theorem rateL_sec (hz : Stable z) (m : Step d z z') :
    sec d (rate γ⟦z⟧) (rate γ⟦z'⟧) ≼' δ (-Exp.L' - Exp.L) :=
  (rate_sec hz.gamma_pos hz.gamma_le (m.bound.nsnd.nsnd.nreal.mono bot_le)
    (by grade tiny [hz.gamma, m.size])).trans (by grade tiny [hz.gamma, hz.rateL])

theorem countL_zero (hx : Stable z) (w : Ul ℝ) :
    countL z w z' = 0 ↔ phL z' = w := by
  rw [countL, div_eq_zero_iff, or_iff_left hx.rateL_pos.ne', sub_eq_zero]

theorem countL_slope {x : Ul Dial} {r : Ul ℝ}
    (hz : Stable z) (hz' : Stable z') (ha : Around x r z)
    (m : Move d z z') (hd : d ≺ₙ r) (hr : r ≺' δ Exp.L) (w : Ul ℝ) :
    sec d (countL x w z) (countL x w z') ≈ₙ sec d γ⟦z⟧ γ⟦z'⟧ := by
  unfold countL phL
  rw [sec_div_const, sec_sub, sec_self, sub_zero]
  have hb : r ≺' γ⟦z⟧ := hr.trans_le hz.gamma.2
  exact phase_sec hz.gamma_pos hz.gamma_le (m.bound.nsnd.nsnd.nreal.mono bot_le)
    ((hd.le.mono bot_le).trans_lt hb)
    (hz.toInitial.sec_bound hz'.toInitial m (Gm_good hz.here))
    ((ha.move.bound.nsymm.nsnd.nsnd.nreal.mono bot_le).trans_lt hb)

end Stable

theorem countS_internal (x : Ul Dial) (w : Ul ℝ) : Internal (countS x w) := by
  unfold countS phS phase
  obtain ⟨F, h⟩ := (Gl_good near_ref).internal
  rw [← h]
  transfer
  trivial

theorem countL_internal (x : Ul Dial) (w : Ul ℝ) : Internal (countL x w) := by
  unfold countL phL phase
  obtain ⟨F, h⟩ := (Gm_good near_ref).internal
  rw [← h]
  transfer
  trivial

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
