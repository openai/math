module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Dither
import Mathlib.Algebra.BigOperators.Field

/-!
# Producing dither bits

Vh1.2. This file gives the rational predictor and an exact digit-update
algorithm from approximate densities. Using lag steps of four for our
carrier. The updater's state is encoded in a natural, so a bit can be
computed by iterating from the left using a single state word.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

@[expose] public section

noncomputable section

open Finset (range)

/-- Predictor on strictly positive lags, coefficient at lag i+1. -/
structure Predictor where
  n : ℕ
  c : ℕ → ℚ

namespace Predictor

variable (p : Predictor)

/-- 1 − predictor. -/
def shape : FilterShape where
  n := p.n + 1
  c
    | 0 => 1
    | i+1 => -(p.c i : ℝ)

def eval (f : ℕ → ℝ) : ℝ := ∑ i ∈ range p.n, (p.c i : ℝ) * f (i+1)

def Bound (C : ℝ) : Prop := ∀ f, (∀ i, |f i| ≤ 1/2) → |p.eval f| ≤ C

def moment (k : ℕ) : ℝ := p.eval fun i => (i : ℝ)^k

lemma order_iff (r : ℕ) : p.shape.Order r ↔ ∀ k < r, p.moment k = 0^k := by
  simp [FilterShape.Order, shape, Finset.sum_range_succ', moment, eval,
    neg_add_eq_zero]

/-! ### Interpolation

Richardson extrapolation. Given reproduction below order r ≥ 1, we
combine the predictor with another copy on K times as distant lags,
annihilating also the r-th moment. Taking K large keeps the sup norm
bound close.
-/

private def lift (r K : ℕ) : Predictor where
  n := K * p.n
  c j :=
    ∑ i ∈ range p.n,
      ((if j = i then (K : ℚ)^r * p.c i else 0)
        - (if j = K * (i+1) - 1 then p.c i else 0)) / (K^r - 1)

private lemma eval_lift (r : ℕ) {K : ℕ} (hK : 0 < K) (f : ℕ → ℝ) :
    (p.lift r K).eval f = ((K : ℝ)^r * p.eval f - p.eval (fun i => f (K*i))) / (K^r - 1) := by
  dsimp only [lift, eval]
  push_cast [apply_ite Rat.cast]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi := Finset.mem_range.mp hi
  have hp : 0 < K * (i+1) := Nat.mul_pos hK (Nat.succ_pos _)
  have hi₁ : i ∈ range (K * p.n) :=
    Finset.mem_range.mpr (hi.trans_le (Nat.le_mul_of_pos_left _ hK))
  have hi₂ : K * (i+1) - 1 ∈ range (K * p.n) := Finset.mem_range.mpr
    ((Nat.sub_lt hp Nat.one_pos).trans_le (Nat.mul_le_mul_left _ hi))
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hi₁, ite_eq_left hi₂,
    Nat.sub_add_cancel hp, mul_assoc]

private lemma moment_lift (r : ℕ) {K : ℕ} (hK : 0 < K) (k : ℕ) :
    (p.lift r K).moment k =
      ((K : ℝ)^r - K^k) * p.moment k / (K^r - 1) := by
  have h :
      p.eval (fun i => ((K*i : ℕ) : ℝ)^k) = (K : ℝ)^k * p.moment k := by
    simp only [moment, eval, Nat.cast_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [moment, eval_lift _ _ hK, h, sub_mul]
  rfl

private lemma step {r : ℕ} (hr : 0 < r) (ho : p.shape.Order r) {C : ℝ}
    (hb : p.Bound C) (hC : C < 0.55) :
    ∃ (q : Predictor) (D : ℝ), q.shape.Order (r+1) ∧ q.Bound D ∧ D < 0.55 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((0.55 + C) / (0.55 - C)))
  obtain ⟨hu, hv⟩ := max_lt_iff.mp hK
  have hp : 0 < K := Nat.cast_pos.mp (zero_lt_one.trans hu)
  have hd : 0 < (K : ℝ)^r - 1 := sub_pos.mpr (one_lt_pow₀ hu hr.ne')
  refine ⟨p.lift r K, ((K : ℝ)^r * C + C) / (K^r - 1), ?_, ?_, ?_⟩
  · rw [order_iff] at ho ⊢
    intro k hk
    rw [p.moment_lift r hp]
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
    · rw [zero_pow hr.ne', sub_self, zero_mul, zero_div]
    rw [ho k h]
    rcases eq_or_ne k 0 with rfl | h
    · rw [pow_zero, pow_zero, mul_one, div_self hd.ne']
    · rw [zero_pow h, mul_zero, zero_div]
  · intro f hf
    rw [p.eval_lift r hp, abs_div, abs_of_pos hd]
    refine div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add ?_ (hb _ (fun _ => hf _)))) hd.le
    have pos : 0 ≤ (K : ℝ)^r := pow_nonneg (Nat.cast_nonneg _) _
    rw [abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (hb f hf) pos
  · have h := (div_lt_iff₀ (sub_pos.mpr hC)).mp (hv.trans_le (le_self_pow₀ hu.le hr.ne'))
    rw [div_lt_iff₀ hd]
    linarith only [h]

lemma exists_order_bound (r : ℕ) : ∃ p : Predictor, p.shape.Order r ∧ p.Bound 0.55 := by
  have h : ∃ (p : Predictor) (D : ℝ), p.shape.Order (r+1) ∧ p.Bound D ∧ D < 0.55 := by
    induction r with
    | zero =>
      refine ⟨⟨1, fun _ => 1⟩, 1/2, ?_, ?_, by norm_num⟩
      · rw [order_iff]
        intro k hk
        obtain rfl : k = 0 := by omega
        simp [moment, eval]
      · intro f hf
        simpa [eval] using hf 1
    | succ r ih =>
      obtain ⟨p, D, ho, hb, hD⟩ := ih
      exact p.step (Nat.succ_pos r) ho hb hD
  obtain ⟨p, D, ho, hb, hD⟩ := h
  exact ⟨p, fun k hk => ho k (Nat.lt_succ_of_lt hk), fun f hf => (hb f hf).trans hD.le⟩

/-! ### Residual digits and word updater -/

section
variable (M : ℕ)

/-- Digit at position j in a word. Radix is resolution M plus one. -/
def digit (word j : ℕ) : ℕ := word / (M+1)^j % (M+1)

/-- Decode a digit as residual in [-1/2, 1/2]. -/
def decode (d : ℕ) : ℝ := (d : ℝ) / M - 1/2

def encode (x : ℝ) : ℕ := ⌊(x + 1/2) * M⌋₊ % (M+1)

lemma encode_le (x : ℝ) : encode M x ≤ M := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos M))

lemma digit_le (w j : ℕ) : digit M w j ≤ M := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos M))

lemma digit_mod (w : ℕ) {j n : ℕ} (h : j < n) :
    digit M (w % (M+1)^n) j = digit M w j := by
  rw [digit, digit, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self w]
  rw [← pow_succ, Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow (M+1) h)]

lemma digit_push (w : ℕ) {d : ℕ} (hd : d ≤ M) (j : ℕ) :
    digit M (d + (M+1)*w) (j+1) = digit M w j := by
  rw [digit, digit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.succ_pos M),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hd), zero_add]

variable {M} (hM : 0 < M)
include hM

lemma decode_le {d : ℕ} (hd : d ≤ M) : |decode M d| ≤ 1/2 := by
  have h₁ : 0 ≤ (d : ℝ) / M := div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg M)
  have h₂ := (div_le_one (Nat.cast_pos (α := ℝ) |>.mpr hM)).mpr (Nat.cast_le.mpr hd)
  rw [decode, abs_le]
  constructor <;> linarith

lemma encode_error {x : ℝ} (hx : |x| ≤ 1/2) : |x - decode M (encode M x)| ≤ 1 / M := by
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have ha : 0 ≤ x + 1/2 := neg_le_iff_add_nonneg.mp (abs_le.mp hx).1
  have hb : x + 1/2 ≤ 1 := by linarith only [(abs_le.mp hx).2]
  have hf := Nat.floor_le (mul_nonneg ha hp.le)
  have hm : ⌊(x + 1/2) * M⌋₊ ≤ M :=
    Nat.cast_le.mp (hf.trans (mul_le_of_le_one_left hp.le hb))
  rw [encode, decode, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm), sub_sub_eq_add_sub,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hf)),
    sub_le_iff_le_add', ← add_div, le_div_iff₀ hp]
  exact (Nat.lt_floor_add_one _).le

end

variable (M : ℕ)

def nearBit (x : ℝ) : Bool := decide (1/2 ≤ x)

/-- Approximate density minus prediction, to quantize. -/
def score (ρ : ℝ) (w : ℕ) : ℝ :=
  ρ - p.eval (fun lag => decode M (digit M w (4 * lag - 1)))

/-- Residual digit after emit. -/
def digitFor (x : ℝ) : ℕ := encode M ((nearBit x).toNat - x)

/-- Word upper bound (strict). -/
def cap : ℕ := (M+1)^(4 * p.n)

/-- Update after one tile, given approximate density. -/
def stepWord (ρ : ℝ) (w : ℕ) : ℕ :=
  (digitFor M (p.score M ρ w) + (M+1)*w) % p.cap M

variable (a : ℕ → ℝ)

/-- State word just before tile i. -/
def state : ℕ → ℕ
  | 0 => 0
  | i+1 => p.stepWord M (a i) (state i)

def atTile (i : ℕ) : ℝ := p.score M (a i) (p.state M a i)

def bit (i : ℕ) : Bool := nearBit (p.atTile M a i)

lemma cap_pos : 0 < p.cap M := pow_pos (Nat.succ_pos M) _

lemma stepWord_lt (ρ w) : p.stepWord M ρ w < p.cap M := Nat.mod_lt _ (p.cap_pos M)

lemma state_lt (i : ℕ) : p.state M a i < p.cap M := by
  cases i with
  | zero => exact p.cap_pos M
  | succ i => rw [state]; exact p.stepWord_lt ..

/-- Residual digits; zero digits at negative indices (residual −1/2). -/
def tape (j : ℤ) : ℕ := if j < 0 then 0 else digitFor M (p.atTile M a j.toNat)

lemma tape_cast (i : ℕ) : p.tape M a i = digitFor M (p.atTile M a i) := by simp [tape]

lemma tape_le (j : ℤ) : p.tape M a j ≤ M := by
  unfold tape
  split
  · exact Nat.zero_le _
  exact encode_le ..

lemma digit_state (i j : ℕ) (hj : j < 4 * p.n) :
    digit M (p.state M a i) j = p.tape M a (i - (j + 1 : ℤ)) := by
  induction i generalizing j with
  | zero =>
    rw [state, digit, Nat.zero_div, Nat.zero_mod, tape, ite_eq_left (by omega)]
  | succ i ih =>
    have he : p.state M a (i+1) =
        (p.tape M a i + (M+1) * p.state M a i) % (M+1)^(4 * p.n) := by
      rw [state, tape_cast]
      rfl
    rw [he, digit_mod _ _ hj]
    cases j with
    | zero =>
      rw [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (p.tape_le ..))]
      congr 1
      omega
    | succ j =>
      rw [digit_push _ _ (p.tape_le ..), ih j (Nat.lt_of_succ_lt hj)]
      congr 1
      omega

lemma atTile_eq (i : ℕ) :
    p.atTile M a i =
      a i - p.eval (fun j => decode M (p.tape M a (i - 4 * (j : ℤ)))) := by
  unfold atTile score eval
  refine congrArg (a i - ·) (Finset.sum_congr rfl ?_)
  intro j hj
  have := Finset.mem_range.mp hj
  dsimp only
  rw [p.digit_state M a i _ (by omega)]
  have h : (i : ℤ) - (((4 * (j+1) - 1 : ℕ) : ℤ) + 1) = i - 4 * ((j+1 : ℕ) : ℤ) := by omega
  rw [h]

lemma shape_eval (f : ℕ → ℝ) :
    ∑ j ∈ range p.shape.n, p.shape.c j * f j = f 0 - p.eval f := by
  simp [shape, Finset.sum_range_succ', eval, sub_eq_add_neg, add_comm]

lemma nearBit_error {x : ℝ} (hx : |x - 1/2| ≤ 1) : |(nearBit x).toNat - x| ≤ (1/2 : ℝ) := by
  rw [abs_le] at hx ⊢
  by_cases h : 1/2 ≤ x
  · rw [nearBit, decide_eq_true h, Bool.toNat_true, Nat.cast_one]
    constructor <;> linarith
  · rw [nearBit, decide_eq_false h, Bool.toNat_false, Nat.cast_zero]
    constructor <;> linarith

/-! ### Dither accuracy -/

variable {p M} (hb : p.Bound 0.55) (hM : 0 < M)
include hb hM

lemma atTile_bound (i : ℕ) (h : |a i - 1/2| ≤ 0.4) :
    |p.atTile M a i - 1/2| ≤ 1 := by
  rw [atTile, score, sub_right_comm]
  exact (abs_sub ..).trans ((add_le_add h
    (hb _ (fun _ => decode_le hM (digit_le ..)))).trans (by norm_num))

lemma feedback (i : ℕ) (h : |a i - 1/2| ≤ 0.4) :
    |(p.bit M a i).toNat - a i -
      ∑ j ∈ range p.shape.n, p.shape.c j * decode M (p.tape M a (i - 4 * (j : ℤ)))| ≤ 1 / M := by
  rw [p.shape_eval (fun j => decode M (p.tape M a (i - 4 * (j : ℤ)))),
    Int.natCast_zero, mul_zero, sub_zero, tape_cast]
  have he (x y z u : ℝ) : x - y - (z - u) = x - (y - u) - z := by abel
  rw [he, ← p.atTile_eq M a]
  exact encode_error hM (nearBit_error (atTile_bound a hb hM i h))

/-- Printing guarantee. Only approximation and agreement on the
band are needed. -/
lemma good (x : Grid) (y : ℕ) {ε : ℝ} (hε : ε ≤ 1/2) (hres : 1 / (M : ℝ) ≤ ε / 2)
    (g : ℝ → ℂ) (bits : ℤ → Bool)
    (hg : ∀ i : ℕ, i < x.count y → ‖g (x.point y i)‖ ≤ 2)
    (ha : ∀ i : ℕ, i < x.count y → |a i - density i (g (x.point y i))| ≤ ε / 2)
    (hp : ∀ i : ℕ, i < x.count y → bits i = p.bit M a i) :
    p.shape.Good x y ε g bits := by
  refine ⟨fun j => decode M (p.tape M a j),
    fun j => (decode_le hM (p.tape_le ..)).trans (by norm_num), ?_⟩
  intro j hj hj'
  lift j to ℕ using hj
  have hj := Int.ofNat_lt.mp hj'
  have hs : |a j - 1/2| ≤ 0.4 :=
    (abs_sub_le ..).trans
      ((add_le_add (ha j hj) (density_bound j (hg j hj))).trans (by linarith only [hε]))
  dsimp only
  rw [hp j hj]
  have he (b d s : ℝ) : b - d - s = b - a j - s + (a j - d) := by abel
  rw [he]
  exact (abs_add_le ..).trans
    ((add_le_add ((feedback a hb hM j hs).trans hres) (ha j hj)).trans (add_halves ε).le)

end Predictor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
