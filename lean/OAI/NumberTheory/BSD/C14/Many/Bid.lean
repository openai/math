module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C14.Scale
public import OAI.NumberTheory.BSD.C14.Many.Schedule

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Filter

variable (u : Param)

/-- Through-depth scale for cone witness. -/
def half := u.P ^ (-0.5 : ℝ)
def scale := 2 * u.P * u.alpha
def ridge := u.P * u.d / Fintype.card u.Γ

lemma half_scale_pos : 0 < half u := Real.rpow_pos_of_pos u.P_pos _
lemma scale_pos : 0 < scale u := mul_pos (mul_pos (by norm_num) u.P_pos) u.alpha_pos
lemma scale_le : scale u ≤ u.P ^ 2 := by unfold scale; money
lemma ridge_pos : 0 < ridge u :=
  div_pos (mul_pos u.P_pos (Nat.cast_pos.mpr u.d_pos)) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Vertical bins: full width N, subdivision into N⁴ pieces per label axis. -/
def bins (N : ℕ+) : Bins u.Γ u.d :=
  ⟨(N : ℕ), (N : ℕ)^4, by positivity, by positivity⟩

lemma z_bound (N i) : |(bins u N).z u.P i| ≤ ridge u * (N : ℕ) := by
  refine ((bins u N).score_bound u.P_pos.le i.2).trans_eq ?_
  unfold ridge Bins.depth
  change _ * (_ * (((N : ℕ) : ℝ) / _)) = _
  ring

lemma size : (Fintype.card u.Γ : ℝ) = (u.D : ℝ)^2 := by
  exact_mod_cast (Nat.card_eq_fintype_card.symm.trans u.card_Γ)

lemma pow_budget (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : d * x ≤ 1 / 2) :
    (1 + x)^d ≤ 1 + 2 * (d * x) := by
  apply le_trans (pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (Real.add_one_le_exp x)) d)
  rw [← Real.exp_nat_mul, ← neg_neg ((d:ℝ)*x), Real.exp_neg, neg_neg]
  have hx' : 0 ≤ d * x := by positivity
  rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  linear_combination 2 * ((d:ℝ)*x) * h

structure Bid (u : Param) where
  w : ℝ
  pos : 0 < w

namespace Bid
variable {u} (b : Bid u)

def c := b.w / u.alpha
def slope := 2 / b.c
def penalty := 2 * b.c * u.T
def active := b.w * u.X
def amp := b.active + b.penalty
def bulk := b.c * u.wid * u.d

/-- Uniform cap for active plus spectator plus sector score. -/
def cap (S : ℝ) (N : ℕ+) := b.active + S + ridge u * (N : ℕ)

/-- Budget for charge gap on subbands. Includes the movement error. -/
def bias := 3 * b.amp * (1 / u.X^10) + b.penalty * u.X ^ (-1/8 : ℝ) + b.c

lemma c_pos : 0 < b.c := div_pos b.pos u.alpha_pos
lemma penalty_pos : 0 < b.penalty := mul_pos (mul_pos (by norm_num) b.c_pos) u.T_pos
lemma active_pos : 0 < b.active := mul_pos b.pos u.X_pos
lemma amp_pos : 0 < b.amp := add_pos b.active_pos b.penalty_pos
lemma bulk_pos : 0 < b.bulk :=
  mul_pos (mul_pos b.c_pos (Nat.cast_pos.mpr u.wid_pos)) (Nat.cast_pos.mpr u.d_pos)

lemma cap_pos {S} (h : 0 ≤ S) (N) : 0 < b.cap S N :=
  add_pos (add_pos_of_pos_of_nonneg b.active_pos h) (mul_pos (ridge_pos _) (by positivity))

lemma bias_pos : 0 < b.bias := by
  have := b.c_pos
  have := b.amp_pos
  have := b.penalty_pos
  have := u.X_pos
  unfold bias
  positivity

lemma penalty_eq : b.penalty * u.X = b.w := by
  rw [penalty, mul_right_comm 2, mul_right_comm _ b.c, c]
  exact mul_div_cancel₀ _ u.alpha_pos.ne'

/-- Active box. We take bandwidth 1/2. -/
def box : Box where
  band := ⟨-Real.log b.c, -Real.log b.c + 1/2, by linarith, by linarith⟩
  h := b.c / u.P
  pos := div_pos b.c_pos u.P_pos

lemma ell : b.box.band.ell = 1/2 := by unfold Band.ell; dsimp [box]; ring
lemma lower : b.box.band.lower = 1 / b.c := by
  rw [Band.lower]; dsimp [box]
  rw [Real.exp_neg, Real.exp_log b.c_pos, one_div]

lemma upper : b.box.band.upper ≤ b.slope := by
  have h := Real.add_one_le_exp (-b.box.band.ell)
  rw [Real.exp_neg, Band.exp_ell, inv_div, b.lower, b.ell, le_div_iff₀ b.box.band.upper_pos] at h
  unfold slope
  linear_combination 2 * h

lemma mass : b.box.m = b.c / (2 * u.P) := by rw [Box.m, ell]; dsimp [box]; ring
lemma inv_mass : b.box.m⁻¹ = scale u / b.w := by
  rw [mass, inv_div, c, div_div_eq_mul_div]; rfl

lemma bias_small : b.bias ≤ b.c * u.T * u.X ^ (-1/10 : ℝ) := by
  unfold bias amp active penalty c
  money only [b.pos]

lemma penalty_large {x : ℝ} (hx : x ≤ 2 * u.P) :
    u.T / b.box.band.lower + b.box.h * x ≤ b.penalty := by
  rw [lower]
  change _ + b.c / u.P * x ≤ 2 * b.c * u.T
  money only [hx, b.c_pos]

lemma margin : b.slope * b.box.h + u.d * ((u.wid : ℝ) / Fintype.card u.Γ) < half u / 2 := by
  rw [size, slope, show b.box.h = b.c / u.P from rfl, ← mul_div_assoc,
    div_mul_cancel₀ _ b.c_pos.ne', half]
  money

structure Ready (S : ℝ) (N : ℕ+) : Prop where
  wide : 40000 * (u.d : ℝ)^2 * u.wid ≤ b.box.band.lower * (N : ℕ)
  tol : 1 / ((N : ℕ) : ℝ) ≤ b.c / (u.P ^ 2)
  score : b.amp + S ≤ ridge u * (N : ℕ)
  age : 1 ≤ b.bulk * (N : ℕ)
  mesh : u.d / (Fintype.card u.Γ : ℝ) < b.box.h / 2 * (N : ℕ)

lemma eventually_ready (S) : ∀ᶠ N in atTop, b.Ready S N := by
  have tn : Tendsto (fun N : ℕ+ => (N : ℕ)) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).mono
      (fun _ h => (Nat.le_succ n).trans h))
  have mul {a : ℝ} (ha : 0 < a) : Tendsto (fun N : ℕ+ => a * (N : ℕ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tn).const_mul_atTop ha
  filter_upwards [
    (mul b.box.band.lower_pos).eventually (eventually_ge_atTop (40000 * (u.d : ℝ)^2 * u.wid)),
    (tendsto_one_div_atTop_nhds_zero_nat.comp tn).eventually
      (ge_mem_nhds (div_pos b.c_pos (pow_pos u.P_pos 2))),
    (mul (ridge_pos u)).eventually (eventually_ge_atTop (b.amp + S)),
    (mul b.bulk_pos).eventually (eventually_ge_atTop 1),
    (mul (half_pos b.box.pos)).eventually (eventually_gt_atTop (u.d / (Fintype.card u.Γ : ℝ)))]
    with N wide tol score age mesh
  exact ⟨wide, tol, score, age, mesh⟩

namespace Ready

variable {b} {S : ℝ} {N : ℕ+} (h : b.Ready S N)
include h

lemma window :
    2 * half u ≤ min (b.box.band.lower * (N : ℕ)) (u.wid : ℝ) / 8 := by
  unfold half
  money only [h.wide]

def schedule (h : b.Ready S N) {e : ℝ} (he : half u ≤ e) : Schedule u.Γ u.d where
  b := bins u N
  Ω := b.box
  l := b.slope
  e := e
  A := u.wid
  P := u.P
  n := (N : ℕ)^2
  A_pos := Nat.cast_pos.mpr u.wid_pos
  P_pos := u.P_pos
  n_pos := by positivity
  slope := b.upper
  margin := b.margin.trans_le (by gcongr)
  few := by rw [Bins.depth, size]; money only [(bins u N).positive]
  fine := by
    dsimp [Bins.mesh, Bins.depth, bins]
    money only [h.mesh, (N.2 : 0 < (N : ℕ)), Fintype.card_pos (α := u.Γ)]

lemma gain {e} (he : half u ≤ e) : 2 * b.amp ≤ (h.schedule he).gain := by
  apply le_trans _ (h.schedule he).gain_lb
  change _ ≤ u.P * (e / (4 * b.slope))
  unfold amp active penalty slope c
  unfold half at he
  money only [b.pos, he]

lemma error {e} (he : half u ≤ e) :
    (h.schedule he).η ≤ 5 * b.bulk / (N : ℕ) := by
  let x := (u.wid : ℝ) / b.box.band.lower / (N : ℕ)
  have hx : 0 ≤ x :=
    div_nonneg (div_nonneg (by positivity) b.box.band.lower_pos.le) (by positivity)
  have small : u.d * x ≤ 1 / 2 := by money only [h.wide, b.box.band.lower_pos, N.2]
  have hN : (0 : ℝ) < (N : ℕ) := by positivity
  have hf : (h.schedule he).factor = (1 + x)^u.d := by
    unfold Schedule.factor Schedule.need
    rw [add_div, div_self (h.schedule he).b.positive.ne']
    rfl
  have ex : u.d * x = b.bulk / (N : ℕ) := by
    unfold x bulk
    rw [b.lower, one_div, div_inv_eq_mul]
    ring
  have k := pow_budget _ hx small
  rw [ex] at k
  have a : 1 / ((h.schedule he).n : ℝ) ≤ b.bulk / (N : ℕ) := by
    dsimp [schedule]
    rw [Nat.cast_pow, sq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hN).mpr h.age) hN.le
  rw [Schedule.η, hf]
  linear_combination k + 3 * a

lemma charge_error {e} (he : half u ≤ e) :
    2 * (b.cap S N + b.penalty) * (h.schedule he).η ≤ b.c := by
  have hc : b.cap S N + b.penalty ≤ 2 * ridge u * (N : ℕ) := by
    have ht := h.score
    unfold amp at ht
    unfold cap
    linear_combination ht
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 from by norm_num))
    (h.error he) (h.schedule he).η_nonneg (by have := ridge_pos u; positivity))
  rw [bulk, ridge, size]
  money only [b.c_pos, N.2]

/-- Uniform fee allowance after amplification. The dependence on the
system constant `C` is absorbed here, using that constant ≤ X. -/
lemma fee_budget {v w C : ℝ}
    (hv₀ : 10000 * (u.d : ℝ)^2 * u.wid ≤ b.box.band.lower * v)
    (hv₁ : b.box.band.lower * v ≤ 40000 * (u.d : ℝ)^2 * u.wid)
    (hw₀ : (u.wid : ℝ) ≤ w) (hw₁ : w ≤ 2 * u.wid)
    (hC₀ : 0 ≤ C) (hC₁ : C ≤ u.X) :
    1 / ((N : ℕ) : ℝ) * b.box.band.upper +
      C * C07.powerFee b.box u.d v w (half u) 3 ≤ u.X ^ 2 := by
  unfold C07.powerFee C07.coneSlack
  rw [b.ell, show b.box.band.lower * b.box.h = 1 / u.P by
    rw [b.lower, show b.box.h = b.c / u.P from rfl, ← mul_div_assoc, div_mul_cancel₀ _ b.c_pos.ne']]
  generalize b.box.band.lower * v = V at *
  have pos : 0 ≤ 2 * w / V := by money only [hw₀, hv₀]
  have sm : u.d * (2 * w / V) ≤ 1 / 2 := by money only [hw₁, hv₀]
  have pow : (1 + 2 * w / V)^u.d ≤ 2 :=
    (pow_budget _ pos sm).trans (by linarith only [sm])
  have pos' : 0 ≤ (1 + 2 * w / V)^u.d := by positivity
  generalize (1 + 2 * w / V)^u.d = Y at *
  have tol : 1 / ((N : ℕ) : ℝ) * b.box.band.upper ≤ 1 := by
    money only [show b.box.band.upper ≤ 2 / b.c from b.upper, h.tol, b.c_pos, N.2]
  apply le_trans (add_le_add tol le_rfl)
  have k : Real.log (u.d * (V + w) / half u) ≤ u.X := by
    unfold half
    money only [hw₀, hw₁, hv₀, hv₁]
  generalize Real.log (u.d * (V + w) / half u) = z at *
  unfold half
  money only [pow, pos', k, hC₀, hC₁]

lemma final_budget :
    2 * (u.X ^ 2 + (b.bias + 1 / (N : ℕ)) * b.box.band.upper) / u.T +
      (1 / (N : ℕ) : ℝ) / b.box.m ≤ u.X ^ (-1/16 : ℝ) := by
  have upper : b.box.band.upper ≤ 2 / b.c := b.upper
  rw [b.mass]
  money only [h.tol, upper, b.bias_small, b.box.band.upper_pos, b.c_pos, N.2]

end Ready

end Bid
end OAI.NumberTheory.BSD.C14.Many
