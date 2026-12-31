module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Layout
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Clock
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs.Green
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# The margin setup and single-block estimates

## Part 1: The margin setup for the parabolic legs

Background: `Defs`.

* Simple helpers to write analytic tube bounds.
* `Setup`: step and clock-chart data on a fixed buffer, with local bounds
  to be used throughout. Supplied by compactness (separate file).
* A small allowance, summable over dyadic levels. Keep the starting level
  of each leg high enough that even this sum is tiny compared to the buffers.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Metric Set OAI.MathematicalPhysics.NewtonianGravity.NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section

/-! ### Analytic tubes -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Image of an open complex ball in a closed complex ball. -/
def Tube (r : ℝ) (f : E → F) (x : E) (y : F) (s : ℝ) : Prop :=
  ABound r (fun p => f p - y) x s

namespace Tube

variable {r s t : ℝ} {f : E → F} {x : E} {y : F} {z : G}

theorem ab (h : Tube r f x y s) : ABound r (fun p => f p - y) x s := h

theorem bound (h : Tube r f x y s) {p : E} (hp : p ∈ ball x r) : dist (f p) y ≤ s :=
  (dist_eq_norm ..).trans_le (h.ab.bound p hp)

protected theorem id (x : E) (r : ℝ) : Tube r (fun p => p) x x r :=
  ABound.sub_center

theorem of_ab (h : ABound r f x s) : Tube r f x 0 s :=
  h.congr (fun _ _ => sub_zero _)

theorem mono (h : Tube r f x y s) (hst : s ≤ t) : Tube r f x y t :=
  h.ab.mono hst

theorem ab_of_zero (h : Tube r f x 0 s) : ABound r f x s :=
  h.ab.congr (fun _ _ => (sub_zero _).symm)

theorem nonneg (h : Tube r f x y s) (hr : 0 < r) : 0 ≤ s :=
  h.ab.nonneg hr

theorem fst {f : E → F × G} {v} (h : Tube r f x v s) :
    Tube r (fun p => (f p).1) x v.1 s :=
  h.ab.fst

theorem snd {f : E → F × G} {v} (h : Tube r f x v s) :
    Tube r (fun p => (f p).2) x v.2 s :=
  h.ab.snd

theorem prodMk {g : E → G} (hf : Tube r f x y s) (hg : Tube r g x z s) :
    Tube r (fun p => (f p, g p)) x (y, z) s :=
  (hf.ab.prodMk hg.ab).mono (max_le le_rfl le_rfl)

theorem congr {f' : E → F} (h : Tube r f x y s) (he : ∀ p, f' p = f p) :
    Tube r f' x y s :=
  (funext he).symm ▸ h

theorem add_ab {g : E → F} (hf : Tube r f x y s) (hg : ABound r g x t) :
    Tube r (fun p => f p + g p) x y (s + t) :=
  (hf.ab.add hg).congr (fun _ _ => add_sub_right_comm ..)

theorem ab_total (h : Tube r f x y s) : ABound r f x (s + ‖y‖) :=
  (h.ab.add (ABound.const y)).congr (fun _ _ => (sub_add_cancel ..).symm)

theorem post {g : F → G} {s'}
    (hf : Tube r f x y s) (hg : ABound s' g y t) (hs : s < s') :
    ABound r (fun p => g (f p)) x t :=
  hg.comp_lt hf.ab hs

theorem comp {g : F → G} {s'}
    (hg : Tube s' g y z t) (hf : Tube r f x y s) (hs : s < s') :
    Tube r (fun p => g (f p)) x z t :=
  hf.post hg.ab hs

end Tube

end

/-! ### Setup -/

/-- Augment a knot with counters (yaw, scaled time). -/
abbrev Aug (Z : Type) := Knot Z × (ℝ × ℝ)

/-- Basic engine and center data. -/
structure Data (P Z : Type) where
  engine : Engine P Z
  p₀ : P
  z₀ : Z
  δ : ℝ

variable {P Z : Type}

namespace Data

variable (d : Data P Z)

def c₀ := d.engine.c d.p₀

/-- Core profile within each block. -/
def band : Set (Knot Z) := profile d.c₀ d.z₀

/-- Core profile at the start of the block. -/
def core : Set (Knot Z) := {y | y ∈ d.band ∧ y.1 ≤ 1}

def e₀ := critical d.c₀

/-- Center for input at clock t (before interpolation along the leg). -/
def anchor (t : ℝ) : Knot Z := (t, d.z₀, d.e₀)

/-- Center for both legs at the turn. -/
def tip : Knot Z := d.anchor 1

/-- Centers where the radial chart is needed. -/
def centers : Set (P × Knot Z) :=
  {d.p₀} ×ˢ insert d.tip d.band

def chart (x : P × Knot Z) : Reduced Z :=
  (x.2.2.1,
   radius (d.engine.κ x.1) (d.engine.c x.1) x.2.1 x.2.2.2,
   velocity (d.engine.c x.1) x.2.1 x.2.2.2)

def mirror (x : P × Knot Z) : Knot Z :=
  turn (d.engine.c x.1) x.2

/-- Energy to use when the clock at turnaround is 1+h. -/
def energy (x : P × ℝ) : ℝ :=
  turnEnergy (d.engine.c x.1) (1 + x.2)

def base : Set (P × ℝ × Knot Z) :=
  {d.p₀} ×ˢ {0} ×ˢ d.band

/-- Data for one step (returns time before scaling). -/
def report (b : Bool) (w : P × ℝ × Knot Z) : Aug Z :=
  let S := d.engine.step b
  let (p, ε, y) := w
  (S.next p ε y, S.yaw p ε y, S.time p ε y)

def deviation [NormedAddCommGroup Z] (b : Bool) (ε : ℝ) (x : P × Knot Z) : Aug Z :=
  let y := x.2
  let v := d.report b (x.1, ε, y)
  (v.1 - (y + (ε ^ (3 : ℕ), 0, 0)), v.2.1, ε ^ (4 : ℕ) * v.2.2)

theorem band_center {y} (hy : y ∈ d.band) : (d.p₀, y) ∈ d.centers :=
  ⟨rfl, Or.inr hy⟩

theorem tip_center : (d.p₀, d.tip) ∈ d.centers :=
  ⟨rfl, Or.inl rfl⟩

theorem base_mem {y} (hy : y ∈ d.band) : (d.p₀, 0, y) ∈ d.base :=
  ⟨rfl, rfl, hy⟩

end Data

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

/-- Common margins on the charts and steps.
Here r fixes the basic state-space buffer; ρ is a smaller buffer, ultimately
for whole-excursion inputs. M bounds fixed chart data and step remainders. -/
structure Setup (P Z : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
    extends Data P Z where
  r : ℝ
  ρ : ℝ
  M : ℝ
  cpos : 0 < toData.c₀
  rpos : 0 < r
  small : 128 * r ≤ 1
  inside : 128 * r ≤ δ
  ρpos : 0 < ρ
  ρsmall : ρ ≤ r / 128
  big : 1 ≤ M
  bound : ∀ x ∈ toData.centers, ‖x‖ + 1 ≤ M
  regular : ∀ x ∈ thickening (64 * r) toData.centers,
    Regular (engine.c x.1) x.2.1 x.2.2.2 ∧ r < (toData.chart x).2.1
  chart_ab : ∀ x ∈ toData.centers, ABound (64 * r) toData.chart x M
  chart_nc : NCOn toData.chart (thickening (64 * r) toData.centers)
  mirror_ab : ABound (64 * r) toData.mirror (p₀, toData.tip) M
  mirror_nc : NCOn toData.mirror (ball (p₀, toData.tip) (64 * r))
  energy_tube : Tube (2 * ρ) toData.energy (p₀, 0) toData.e₀ (r / 128)
  energy_nc : NCOn toData.energy (ball (p₀, 0) (2 * ρ))
  dev_ab : ∀ b, ∀ y ∈ toData.band, ∀ ε : ℝ, 0 < ε → ε ≤ r →
    ABound (32 * r) (toData.deviation b ε) (p₀, y) (M * ε ^ (4 : ℕ))
  report_nc : ∀ b, NCOn (toData.report b) (thickening (64 * r) toData.base)

namespace Setup

variable (d : Setup P Z)

theorem Mpos : 0 < d.M := lt_of_lt_of_le zero_lt_one d.big

theorem ρ_lt : d.ρ < d.r := by est [d.ρsmall, d.rpos]

theorem r_lt : d.r < 1 := by est [d.small]

theorem e₀_neg : d.e₀ < 0 := critical_neg d.cpos

theorem c_pos {p : P} (hp : dist p d.p₀ < 64 * d.r) : 0 < d.engine.c p :=
  (d.regular (p, d.tip)
    (ball_subset_thickening d.tip_center _
      (by rwa [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]))).1.pos

theorem good {p : P} {y y₀ : Knot Z} (hy : y₀ ∈ d.band)
    (h : dist (p, y) (d.p₀, y₀) < 64 * d.r) :
    Good d.c₀ d.z₀ d.δ (d.engine.c p) y :=
  ⟨⟨y₀, hy, lt_of_lt_of_le ((le_max_right _ _).trans_lt h) (by est [d.inside, d.rpos])⟩,
   (d.regular (p, y) (ball_subset_thickening (d.band_center hy) _ h)).1⟩

theorem knot_bound {y : Knot Z} (hy : (d.p₀, y) ∈ d.centers) : ‖y‖ + 1 ≤ d.M :=
  (add_le_add_left (norm_snd_le (d.p₀, y)) _).trans (d.bound _ hy)

/-! ### Summable error budgets -/

/-- An allowance at level k. -/
def fee (k : ℕ) : ℝ := (64 * d.M / d.r) * dy k

/-- Only work with levels this high. -/
def High (k : ℕ) : Prop := 2 * d.fee k ≤ d.ρ / 128

/-- Only go to the turn after sufficiently many blocks. -/
def Long (n : ℕ) : Prop := (1 / 8 : ℝ) ^ n ≤ d.ρ / 128

private theorem factor_pos : 0 < 64 * d.M / d.r :=
  div_pos (mul_pos (by norm_num) d.Mpos) d.rpos

theorem fee_pos (k : ℕ) : 0 < d.fee k :=
  mul_pos d.factor_pos (dy_pos _)

theorem fee_mul (k : ℕ) : d.fee k * d.r = 64 * d.M * dy k := by
  unfold fee
  rw [mul_right_comm, div_mul_cancel₀ _ d.rpos.ne']

theorem dy_le_fee (k : ℕ) : dy k ≤ d.fee k :=
  le_mul_of_one_le_left (dy_pos k).le (by est [d.rpos, d.small, d.big])

theorem fee_antitone : Antitone d.fee :=
  fun _ _ h => mul_le_mul_of_nonneg_left (dy_antitone h) d.factor_pos.le

theorem fee_add (i j : ℕ) : d.fee (i + j) = d.fee i * dy j := by
  unfold fee
  rw [dy_add, mul_assoc]

open Filter

theorem tendsto_fee : Tendsto d.fee atTop (𝓝 0) :=
  mul_zero (64 * d.M / d.r) ▸ tendsto_dy.const_mul _

theorem eventually_high : ∀ᶠ k in atTop, d.High k := by
  have hp : 0 < (d.ρ / 128) / 2 := by est [d.ρpos]
  exact (d.tendsto_fee.eventually (ge_mem_nhds hp)).mono
    (fun _ h => (le_div_iff₀' zero_lt_two).mp h)

theorem eventually_long : ∀ᶠ n in atTop, d.Long n :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
    (ge_mem_nhds (by est [d.ρpos] : 0 < d.ρ / 128))

variable {d}

namespace High

variable {J : ℕ} (h : d.High J)
include h

theorem mono {k : ℕ} (hk : J ≤ k) : d.High k :=
  (mul_le_mul_of_nonneg_left (d.fee_antitone hk) zero_le_two).trans h

theorem add (j : ℕ) : d.High (J + j) := h.mono (Nat.le_add_right ..)

theorem fee_le : d.fee J ≤ d.ρ / 256 := by unfold High at h; est [h]

theorem fee_tiny : d.fee J < 1 / 128 := by est [h.fee_le, d.ρ_lt, d.r_lt]

theorem dy_le : dy J ≤ d.r := (d.dy_le_fee _).trans (by est [h.fee_le, d.ρpos, d.ρ_lt])

theorem sum_fee (n : ℕ) : ∑ j ∈ Finset.range n, d.fee (J + j) ≤ d.ρ / 128 := by
  refine le_trans (dy_sum_mul d.factor_pos.le J n) ?_
  rw [mul_assoc]
  exact h

theorem sum_fee_mul (n : ℕ) : ∑ j ∈ Finset.range n, d.fee (J + j) * d.r ≤ d.ρ / 128 :=
  (Finset.sum_le_sum (fun _ _ => mul_le_of_le_one_right (d.fee_pos _).le d.r_lt.le)).trans
    (h.sum_fee n)

end High

theorem Long.pos {n : ℕ} (h : d.Long n) : 0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  rw [Long, pow_zero] at h
  est [h, d.ρ_lt, d.r_lt]

end Setup

end

/-!
## Part 2: One block

A block at level k consists of 7·8^k steps, so it adds 7 to the
model clock; then we change to level k+1. This file controls single
blocks analytically. In particular the error budgets (`fee`) will
cover the nonlinear displacements in a sequence of such blocks.

Throughout a block we carry two counters: total yaw and scaled total
time. The time scale is local to the block; in a step we add ε⁴ times
the physical elapsed time (ε = 2^{-k}). Thus both increments are
O(ε⁴).
-/

/-! ### Diagonal slopes -/

section

variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Diagonal linear part on knots. -/
def diagonal (a b c : ℝ) : Knot Z →L[ℝ] Knot Z :=
  (Green.scale ℝ a).prodMap ((Green.scale Z b).prodMap (Green.scale ℝ c))

/-- Slope of the block map under the radial model. -/
def slope : Knot Z →L[ℝ] Knot Z :=
  diagonal Z (1 / 8) 1 4

variable {Z}

theorem diagonal_apply (a b c : ℝ) (y : Knot Z) :
    diagonal Z a b c y = (a * y.1, b • y.2.1, c * y.2.2) :=
  rfl

theorem diagonal_le {a b c m : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    ‖diagonal Z a b c‖ ≤ m :=
  Green.prodMap_norm_le ((Green.scale_norm_le _).trans ha)
    (Green.prodMap_norm_le ((Green.scale_norm_le _).trans hb) ((Green.scale_norm_le _).trans hc))

theorem slope_le : ‖slope Z‖ ≤ 4 :=
  diagonal_le (by est) (by est) (by est)

theorem norm_slope_lower (y : Knot Z) : ‖y‖ ≤ 8 * ‖slope Z y‖ := by
  let B := diagonal Z 8 1 (1 / 4)
  have h : B (slope Z y) = y := by
    simp only [B, slope, diagonal_apply, one_smul, ← mul_assoc]
    norm_num
  calc
    ‖y‖ = ‖B (slope Z y)‖ := congrArg norm h.symm
    _ ≤ _ := B.le_of_opNorm_le (diagonal_le (by est) (by est) (by est)) _

theorem scale_two (y : Knot Z) : scale 2 y = slope Z y := by
  simp only [scale, slope, diagonal_apply, one_smul, one_div, inv_mul_eq_div]
  norm_num

end

/-! ### Through a block -/

namespace Setup

variable {Z P : Type}

section
variable [Zero Z]

def shift (k m : ℕ) : Knot Z := (m * dy k ^ (3 : ℕ), 0, 0)

theorem shift_zero (k : ℕ) : shift k 0 = (0 : Knot Z) := by
  rw [shift, Nat.cast_zero, zero_mul]; rfl

theorem shift_one (k : ℕ) :
    shift k 1 = ((dy k ^ (3 : ℕ), 0, 0) : Knot Z) := by
  rw [shift, Nat.cast_one, one_mul]

theorem shift_steps (k : ℕ) : shift k (steps k) = ((7, 0, 0) : Knot Z) := by
  rw [shift, steps_dy_cube]

end

theorem shift_succ [AddZeroClass Z] (k m : ℕ) :
    shift k (m + 1) = (shift k m + shift k 1 : Knot Z) := by
  simp only [shift, Nat.cast_add, add_mul, Prod.mk_add_mk, add_zero]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable (d : Setup P Z) (b : Bool) (k : ℕ)

/-- Block-local one-step update. -/
def tick (p : P) (u : Aug Z) : Aug Z :=
  let v := d.report b (p, dy k, u.1)
  (v.1, u.2 + (v.2.1, dy k ^ (4 : ℕ) * v.2.2))

theorem tick_eq (p : P) (u : Aug Z) :
    d.tick b k p u =
     (u + (shift k 1, 0)) + d.deviation b (dy k) (p, u.1) := by
  rw [shift_one]
  apply Prod.ext
  · exact (add_sub_cancel ..).symm
  · rw [Prod.snd_add, Prod.snd_add, add_zero]
    rfl

/-- Run for m steps in this block. -/
def run (m : ℕ) (x : P × Knot Z) : Aug Z :=
  (d.tick b k x.1)^[m] (x.2, 0)

theorem run_zero (x : P × Knot Z) : d.run b k 0 x = (x.2, 0) := rfl

theorem run_succ (m : ℕ) (x : P × Knot Z) :
    d.run b k (m + 1) x = d.tick b k x.1 (d.run b k m x) :=
  Function.iterate_succ_apply' ..

theorem run_next (m : ℕ) (x : P × Knot Z) :
    (d.run b k (m + 1) x).1 = (d.engine.step b).next x.1 (dy k) (d.run b k m x).1 := by
  rw [run_succ]; rfl

/-- Displacement from the model at each stage. -/
def error (m : ℕ) (x : P × Knot Z) : Aug Z :=
  d.run b k m x - (x.2 + shift k m, 0)

theorem run_eq (m : ℕ) (x : P × Knot Z) :
    d.run b k m x = (x.2 + shift k m, 0) + d.error b k m x :=
  (add_sub_cancel ..).symm

theorem error_zero (x : P × Knot Z) : d.error b k 0 x = 0 := by
  rw [error, run_zero, shift_zero, add_zero, sub_self]

theorem error_succ (m : ℕ) (x : P × Knot Z) :
    d.error b k (m + 1) x =
      d.error b k m x + d.deviation b (dy k) (x.1, (d.run b k m x).1) := by
  have hs : ((x.2 + shift k (m + 1), 0) : Aug Z) =
      (x.2 + shift k m, 0) + (shift k 1, 0) := by
    exact Prod.ext (by rw [shift_succ, ← add_assoc]; rfl) (add_zero _).symm
  rw [error, run_succ, tick_eq, hs, add_sub_right_comm, add_sub_add_right_eq_sub, error]

variable {k}

theorem shift_mem {m : ℕ} {y : Knot Z} (hy : y ∈ d.core) (hm : m ≤ steps k) :
    y + shift k m ∈ d.band := by
  have hm0 : 0 ≤ (m : ℝ) * dy k ^ (3 : ℕ) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (dy_pos _).le _)
  have hm7 : (m : ℝ) * dy k ^ (3 : ℕ) ≤ 7 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (pow_nonneg (dy_pos _).le _)).trans_eq
      (steps_dy_cube k)
  refine ⟨⟨hy.1.1.1.trans (le_add_of_nonneg_right hm0), ?_⟩, ?_⟩
  · exact (add_le_add hy.2 hm7).trans_eq (by norm_num)
  · simpa [shift] using hy.1.2

/-! #### Accumulating displacement on a tube -/

private def allowance (k m : ℕ) : ℝ := (m : ℝ) * (d.M * dy k ^ (4 : ℕ))

private theorem allowance_le {m : ℕ} (hm : m ≤ steps k) :
    4 * d.allowance k m ≤ d.fee k * d.r := by
  rw [d.fee_mul, allowance]
  calc
    _ ≤ 4 * ((steps k : ℝ) * (d.M * dy k ^ (4 : ℕ))) := by
      gcongr
      · exact mul_nonneg d.Mpos.le (pow_nonneg (dy_pos _).le _)
    _ = 4 * (steps k * dy k ^ (3 : ℕ)) * d.M * dy k := by est
    _ ≤ _ := by rw [steps_dy_cube]; est [d.Mpos, dy_pos k]

private theorem allowance_small (hk : d.High k) {m : ℕ} (hm : m ≤ steps k) :
    d.allowance k m ≤ d.r := by
  est [d.allowance_le hm, d.rpos, hk.fee_tiny]

private theorem run_tube_aux {m : ℕ} {y : Knot Z}
    (he : ABound (16 * d.r) (d.error b k m) (d.p₀, y) d.r) :
    Tube (16 * d.r) (d.run b k m) (d.p₀, y) (y + shift k m, 0) (17 * d.r) := by
  have hx := (Tube.id (d.p₀, y) (16 * d.r)).snd
  have ht : Tube (16 * d.r) (fun x => x.2 + shift k m) (d.p₀, y) (y + shift k m) (16 * d.r) :=
    hx.ab.congr (fun _ _ => add_sub_add_right_eq_sub ..)
  refine ((((ht.prodMk (Tube.of_ab (ABound.zero.mono ?_))).add_ab he).congr
    (d.run_eq b k m)).mono ?_)
  all_goals est [d.rpos]

private theorem error_ab (hk : d.High k) {m : ℕ} {y : Knot Z}
    (hy : y ∈ d.core) (hm : m ≤ steps k) :
    ABound (16 * d.r) (d.error b k m) (d.p₀, y) (d.allowance k m) := by
  induction m with
  | zero =>
    rw [allowance, Nat.cast_zero, zero_mul]
    exact ABound.zero.congr (fun x _ => d.error_zero b k x)
  | succ m ih =>
    have hm' := Nat.le_of_succ_le hm
    have he := ih hm'
    have ht := d.run_tube_aux b (he.mono (d.allowance_small hk hm'))
    have hp := (Tube.id (d.p₀, y) (16 * d.r)).fst.mono
      (show 16 * d.r ≤ 17 * d.r by est [d.rpos])
    have hd := d.dev_ab b _ (d.shift_mem hy hm') (dy k) (dy_pos _) hk.dy_le
    have hadd := he.add ((hp.prodMk ht.fst).post hd (by est [d.rpos]))
    refine (hadd.congr (fun x _ => d.error_succ b k m x)).mono ?_
    rw [allowance, allowance, Nat.cast_succ, add_one_mul]

theorem run_tube (hk : d.High k) {m : ℕ} {y : Knot Z}
    (hy : y ∈ d.core) (hm : m ≤ steps k) :
    Tube (16 * d.r) (d.run b k m) (d.p₀, y) (y + shift k m, 0) (17 * d.r) :=
  d.run_tube_aux b ((d.error_ab b hk hy hm).mono (d.allowance_small hk hm))

theorem run_cost (hk : d.High k) {m : ℕ} {y : Knot Z}
    (hy : y ∈ d.core) (hm : m ≤ steps k) :
    ABound (16 * d.r) (fun x => (d.run b k m x).2) (d.p₀, y) (d.fee k * d.r) := by
  refine ((d.error_ab b hk hy hm).snd.congr (fun _ _ => (sub_zero _).symm)).mono ?_
  est [d.allowance_le hm, d.rpos, d.fee_pos k]

theorem run_pair_tube (hk : d.High k) {m : ℕ} {y : Knot Z}
    (hy : y ∈ d.core) (hm : m ≤ steps k) :
    Tube (16 * d.r) (fun x => (x.1, (d.run b k m x).1)) (d.p₀, y)
      (d.p₀, y + shift k m) (17 * d.r) :=
  ((Tube.id _ _).fst.mono (by est [d.rpos])).prodMk (d.run_tube b hk hy hm).fst

/-- Safe block input. -/
def Safe (x : P × Knot Z) : Prop :=
  ∃ y ∈ d.core, dist x (d.p₀, y) ≤ 8 * d.r

namespace Safe

variable {d} {x : P × Knot Z}

theorem run_near (hk : d.High k) (hx : d.Safe x) {m : ℕ} (hm : m ≤ steps k) :
    ∃ y ∈ d.band, dist (x.1, (d.run b k m x).1) (d.p₀, y) ≤ 17 * d.r := by
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨_, d.shift_mem hy hm, (d.run_pair_tube b hk hy hm).bound
    (mem_ball.mpr (hd.trans_lt (by est [d.rpos])))⟩

theorem run_good (hk : d.High k) (hx : d.Safe x) {m : ℕ} (hm : m ≤ steps k) :
    Good d.c₀ d.z₀ d.δ (d.engine.c x.1) (d.run b k m x).1 := by
  obtain ⟨y, hy, hd⟩ := hx.run_near b hk hm
  exact d.good hy (hd.trans_lt (by est [d.rpos]))

end Safe

/-! ### Bounds at intermediate steps (for fast evaluation) -/

omit [NormedSpace ℝ Z] [Coord Z] in
theorem shift_norm_one (k : ℕ) : ‖(shift k 1 : Knot Z)‖ = dy k ^ (3 : ℕ) := by
  have h := pow_nonneg (dy_pos k).le 3
  rw [shift_one, Prod.norm_def, Real.norm_of_nonneg h]
  rw [show ((0, 0) : Z × ℝ) = 0 from rfl, norm_zero, max_eq_left h]

theorem tick_ab (hk : d.High k) {x : P × Knot Z}
    (hx : d.Safe x) {m : ℕ} (hm : m ≤ steps k) :
    ABound d.r (fun u => d.tick b k x.1 u - u) (d.run b k m x)
      (2 * dy k ^ (3 : ℕ)) := by
  obtain ⟨y, hy, hd⟩ := hx.run_near b hk hm
  have h := d.dev_ab b _ hy (dy k) (dy_pos _) hk.dy_le
  let z := d.run b k m x
  have h' : ABound d.r (d.deviation b (dy k)) (x.1, z.1) _ :=
    h.move (add_le_add_left hd _ |>.trans (by est [d.rpos]))
  have h'' : ABound d.r (fun u : Aug Z => d.deviation b (dy k) (x.1, u.1)) z
      (d.M * dy k ^ (4 : ℕ)) := by
    refine h'.comp (x := z) (f := fun u => (x.1, u.1)) ?_ d.rpos
    have hp : Tube d.r (fun _ => x.1) z x.1 d.r :=
      (ABound.zero.mono d.rpos.le).congr (fun _ _ => sub_self _)
    exact hp.prodMk (Tube.id z d.r).fst
  refine (((ABound.const (shift k 1, 0)).add h'').congr ?_).mono ?_
  · intro u _
    dsimp only
    rw [tick_eq, add_assoc, add_sub_cancel_left]
  · rw [Prod.norm_def, shift_norm_one, norm_zero,
      max_eq_left (pow_nonneg (dy_pos k).le 3), two_mul]
    have hb : d.M * dy k ≤ 1 := by
      est [d.fee_mul k, hk.fee_tiny, d.r_lt, d.rpos]
    exact add_le_add_right (by est [hb, dy_pos k]) _

theorem tick_base (hk : d.High k) {x : P × Knot Z}
    (hx : d.Safe x) {m : ℕ} (hm : m ≤ steps k) {u : Aug Z}
    (hu : u ∈ ball (d.run b k m x) d.r) :
    (x.1, dy k, u.1) ∈ thickening (64 * d.r) d.base := by
  obtain ⟨y, hy, hd⟩ := hx.run_near b hk hm
  apply ball_subset_thickening (d.base_mem hy)
  have hp : dist x.1 d.p₀ ≤ 17 * d.r := (le_max_left ..).trans hd
  have hq : dist (d.run b k m x).1 y ≤ 17 * d.r := (le_max_right ..).trans hd
  have hu' : dist u.1 (d.run b k m x).1 < d.r := (le_max_left ..).trans_lt hu
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, Real.norm_of_nonneg (dy_pos k).le]
  refine max_lt (hp.trans_lt (by est [d.rpos])) (max_lt
    (hk.dy_le.trans_lt (by est [d.rpos])) ?_)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le hu' hq).trans (by est [d.rpos]))

/-! ### Map to the next block -/

variable (k)

/-- The next block starts with these knots, at level k+1. -/
def advance (x : P × Knot Z) : Knot Z :=
  scale 2 (d.run b k (steps k) x).1

/-- The error term in this block map. -/
def residual (x : P × Knot Z) : Knot Z :=
  slope Z (d.error b k (steps k) x).1

theorem advance_eq (x : P × Knot Z) :
    d.advance b k x = slope Z (x.2 + (7, 0, 0)) + d.residual b k x := by
  rw [advance, scale_two, run_eq, shift_steps, Prod.fst_add, map_add, residual]

theorem advance_sub (x x' : P × Knot Z) :
    d.advance b k x - d.advance b k x' =
      slope Z (x.2 - x'.2) + (d.residual b k x - d.residual b k x') := by
  rw [advance_eq, advance_eq, add_sub_add_comm, ← map_sub, add_sub_add_right_eq_sub]

variable {k}

theorem residual_ab (hk : d.High k) {y : Knot Z} (hy : y ∈ d.core) :
    ABound (16 * d.r) (d.residual b k) (d.p₀, y) (d.fee k * d.r) := by
  have h := d.error_ab b hk hy le_rfl
  exact (h.fst.clm _).mono
    ((mul_le_mul_of_nonneg_right slope_le (h.nonneg (by est [d.rpos]))).trans
      (d.allowance_le le_rfl))

namespace Safe

variable {d} {x x' : P × Knot Z}

theorem residual_le (hk : d.High k) (hx : d.Safe x) :
    ‖d.residual b k x‖ ≤ d.fee k * d.r := by
  obtain ⟨_, hy, hd⟩ := hx
  exact (d.residual_ab b hk hy).bound x (mem_ball.mpr (hd.trans_lt (by est [d.rpos])))

theorem residual_lip (hk : d.High k) (hx : d.Safe x) (hx' : d.Safe x') :
    dist (d.residual b k x) (d.residual b k x') ≤ d.fee k * dist x x' := by
  rcases le_total (2 * d.r) (dist x x') with h | h
  · calc
      _ ≤ _ := dist_le_norm_add_norm ..
      _ ≤ _ := add_le_add (hx.residual_le b hk) (hx'.residual_le b hk)
      _ = d.fee k * (2 * d.r) := by est
      _ ≤ _ := mul_le_mul_of_nonneg_left h (d.fee_pos k).le
  · obtain ⟨y, hy, hd⟩ := hx
    have h₁ : x ∈ closedBall (d.p₀, y) (10 * d.r) := hd.trans (by est [d.rpos])
    have h₂ : x' ∈ closedBall (d.p₀, y) (10 * d.r) := calc
      dist x' (d.p₀, y) ≤ _ := dist_triangle x' x _
      _ ≤ _ := add_le_add ((dist_comm ..).trans_le h) hd
      _ = 10 * d.r := by est
    refine ((d.residual_ab b hk hy).lip (by est [d.rpos]) h₁ h₂).trans
      (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    est [d.rpos, d.fee_pos k]

theorem forward (hk : d.High k) (hx : d.Safe x) (hx' : d.Safe x') :
    dist (x.1, d.advance b k x) (x'.1, d.advance b k x') ≤ 5 * dist x x' := by
  have h₁ : dist x.1 x'.1 ≤ dist x x' := le_max_left ..
  have h₂ : dist x.2 x'.2 ≤ dist x x' := le_max_right ..
  rw [Prod.dist_eq]
  refine max_le (h₁.trans (by est)) ?_
  dsimp only
  rw [dist_eq_norm, advance_sub]
  est [h₂, hx.residual_lip b hk hx', (slope Z).le_of_opNorm_le slope_le (x.2 - x'.2), hk.fee_tiny]

theorem backward (hk : d.High k) (hx : d.Safe x) (hx' : d.Safe x') :
    dist x x' ≤ 10 * dist (x.1, d.advance b k x) (x'.1, d.advance b k x') := by
  have h := norm_slope_lower (x.2 - x'.2)
  rw [eq_sub_of_add_eq (d.advance_sub b k x x').symm] at h
  change _ ≤ 10 * max (dist x.1 x'.1) (dist (d.advance b k x) (d.advance b k x'))
  have hm : dist x x' = max (dist x.1 x'.1) (dist x.2 x'.2) := rfl
  est [h, hx.residual_lip b hk hx', hm, hk.fee_tiny]

theorem advance_reduced (hk : d.High k) (hx : d.Safe x) :
    toReduced (d.engine.κ x.1) (d.engine.c x.1) b (dy (k + 1)) (d.advance b k x) =
      toReduced (d.engine.κ x.1) (d.engine.c x.1) b (dy k)
        (d.run b k (steps k) x).1 := by
  rw [dy_succ]
  exact toReduced_scale (hx.run_good b hk le_rfl).2 (by norm_num) _ _ _

end Safe

end Setup
end Legs
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
