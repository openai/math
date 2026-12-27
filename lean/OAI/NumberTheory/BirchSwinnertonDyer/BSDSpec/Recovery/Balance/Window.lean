module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Weighted
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The envelope, the balanced weight, and its interior charge

Parameters: `t` center (6ℓ); `b` for the smaller exponent (θ₀);
`a` a small constant to narrow the central window.
All estimates are pointwise given the hypotheses `Ready` at that scale.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

open Moment

@[expose] public section

def t (ℓ : ℝ) := 6 * ℓ
def h (a ℓ : ℝ) := 50 * a * ℓ

def slope (a : ℝ) := 100/a + 1
def cut (a ℓ x : ℝ) := max (|x| - a*ℓ) 0

/-- Logarithm of the envelope. -/
def roof (a b ℓ x : ℝ) := b * (t ℓ + 2*x) - (100/a) * cut a ℓ x

structure Room (a b ℓ : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  limit : b + 50*a ≤ 1/2
  high : 2 ≤ ℓ
  wide : 4 ≤ a*ℓ
  tall : slope a ≤ exp (50*ℓ) / 2
  many : 16*ℓ ≤ exp (a*ℓ)

structure Ready (a b ℓ : ℝ) (c : ℕ → ℂ) : Prop extends Room a b ℓ where
  small : ∀ n ∈ terms ℓ, ‖c n‖ ≤ exp (a*ℓ - log n / 2)
  vanish : ∀ n : ℕ, ¬ IsPrimePow n → c n = 0
  unit : ∀ v ∈ Set.Icc (5*ℓ) (7*ℓ), ∃ s : Finset ℕ,
    (∀ n ∈ s, n ∈ terms ℓ ∧ |log n - v| ≤ 1) ∧
    4 * exp (slope a - 2*b*v) ≤ energy c s

variable {a b ℓ : ℝ} {c : ℕ → ℂ}

namespace Room
variable (H : Room a b ℓ)
include H

lemma pos : 0 < ℓ := by linarith [H.high]

lemma a_le : a ≤ 1/100 := by linarith [H.b_pos,H.limit]

lemma b_le : b ≤ 1/2 := by linarith [H.a_pos,H.limit]

lemma steep : 1 ≤ 100 / a := by
  rw [le_div_iff₀ H.a_pos]; linarith [H.a_le]

lemma slope_pos : 0 < slope a := by unfold slope; linarith [H.steep]

lemma roof_cap (x : ℝ) : roof a b ℓ x ≤ 4*ℓ := by
  have cut0 : 0 ≤ cut a ℓ x := le_max_right _ _
  have cutx : x ≤ a*ℓ + cut a ℓ x := by
    unfold cut
    linarith [le_abs_self x, le_max_left (|x| - a*ℓ) 0]
  have xle : 2*b*x ≤ a*ℓ + cut a ℓ x :=
    (mul_le_mul_of_nonneg_left cutx (by linarith [H.b_pos])).trans
      (mul_le_of_le_one_left (by linarith [H.wide]) (by linarith [H.b_le]))
  unfold roof t
  linarith [H.high,mul_le_mul_of_nonneg_right H.steep cut0,
    mul_le_mul_of_nonneg_right H.b_le H.pos.le, mul_le_mul_of_nonneg_right H.a_le H.pos.le]

lemma roof_le (x : ℝ) : roof a b ℓ x ≤ b * (t ℓ + 2*x) := by
  exact sub_le_self _ (mul_nonneg (by linarith [H.steep]) (le_max_right _ _))

lemma roof_mod (x y : ℝ) :
    roof a b ℓ x - roof a b ℓ y ≤ slope a * |x-y| := by
  have cu : cut a ℓ y - cut a ℓ x ≤ |x-y| := by
    rw [sub_le_iff_le_add, cut, cut]
    exact max_le
      (by linarith [le_max_left (|x| - a*ℓ) 0,
        (abs_le.mp (abs_abs_sub_abs_le x y)).1])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  have lin : 2*b*(x-y) ≤ |x-y| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [H.b_pos])).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [H.b_le]))
  unfold roof slope
  linarith [mul_le_mul_of_nonneg_left cu (show 0 ≤ 100/a by linarith [H.steep])]

def task (c : ℕ → ℂ) : Setup ℕ where
  s := terms ℓ
  v n := log n - t ℓ
  c n := ‖c n‖^2
  nn _ _ := sq_nonneg _
  W := roof a b ℓ
  cap := 4*ℓ
  bounded := H.roof_cap
  slope := Balance.slope a
  mod := H.roof_mod

end Room

def root (w : ℝ → ℝ) (x : ℝ) := √(w x)

structure Solution (a b ℓ : ℝ) (c : ℕ → ℂ) (w : ℝ → ℝ) : Prop
    extends Ready a b ℓ c where
  fix : Fixed (toRoom.task c) w

lemma Ready.solution (H : Ready a b ℓ c) : ∃ w, Solution a b ℓ c w := by
  obtain ⟨w,hw⟩ := (H.toRoom.task c).fixed
  exact ⟨w,H,hw⟩

lemma nn (ℓ) (c) (w) (x n) : 0 ≤ charge (t ℓ) c (root w) x n := sq_nonneg _

namespace Solution

variable {w : ℝ → ℝ} (H : Solution a b ℓ c w)
include H

lemma positive (x) : 0 < root w x := sqrt_pos.mpr (H.fix.pos x)

lemma cap (x) : w x ≤ exp (roof a b ℓ x) := H.fix.env x

lemma edge (x) : w x ≤ exp (b * (t ℓ + 2*x)) :=
  (H.cap x).trans (exp_monotone (H.toRoom.roof_le x))

lemma sq (x) : root w x ^2 = w x := sq_sqrt (H.fix.pos x).le

lemma bound (x) : root w x ≤ exp (4*ℓ) :=
  sqrt_le_iff.mpr ⟨(exp_pos _).le,
    (H.cap x).trans (by rw [pow_two, ← exp_add, exp_le_exp]; linarith [H.toRoom.roof_cap x, H.high])⟩

lemma modulus (x y) : w x ≤ exp (slope a * |x-y|) * w y := H.fix.local_bound x y

lemma near {R : ℝ} (hR : exp (100*ℓ) ≤ R) (x y : ℝ) (hy : |x-y| ≤ 2 / √R) :
    root w x ≤ 2 * root w y := by
  have low : exp (50*ℓ) ≤ √R :=
    le_sqrt_of_sq_le (by rw [pow_two, ← exp_add, show 50*ℓ+50*ℓ=100*ℓ by ring]; exact hR)
  have p : 0 < √R := (exp_pos _).trans_le low
  have mod : slope a * |x-y| ≤ 1 := calc
    _ ≤ √R / 2 * (2 / √R) :=
      mul_le_mul (H.tall.trans (by gcongr)) hy (abs_nonneg _) (by positivity)
    _ = 1 := by field_simp
  apply le_of_sq_le_sq _ (by linarith [H.positive y])
  rw [mul_pow,H.sq,H.sq]
  exact (H.modulus x y).trans
    (mul_le_mul_of_nonneg_right
      ((exp_monotone mod).trans (by linarith [exp_one_lt_three])) (H.fix.pos y).le)

lemma gain (x y : ℝ) (hxy : -ℓ ≤ x+y) :
    root w x * root w y ≤ exp ((t ℓ+x+y-h a ℓ) * (b+50*a)-a*ℓ) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow, H.sq, H.sq]
  refine (mul_le_mul (H.edge x) (H.edge y) (H.fix.pos y).le (exp_pos _).le).trans ?_
  rw [pow_two, ← exp_add, ← exp_add, exp_le_exp]
  unfold t h
  linarith [H.wide, mul_le_mul_of_nonneg_left hxy H.a_pos.le,
    mul_le_mul_of_nonneg_left H.limit (show 0≤a*ℓ by linarith [H.wide])]

lemma value (x n) :
    charge (t ℓ) c (root w) x n = ‖c n‖^2 * w x * w (log n - t ℓ - x) := by
  rw [charge,mul_pow,mul_pow,H.sq,H.sq]

lemma account (x) :
    w x / exp (roof a b ℓ x) + ∑ n ∈ terms ℓ, charge (t ℓ) c (root w) x n = 1 := by
  simp_rw [H.value]
  exact H.fix.balance x

lemma upper (x) {s : Finset ℕ} (hs : s ⊆ terms ℓ) :
    ∑ n ∈ s, charge (t ℓ) c (root w) x n ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => nn ..)).trans ?_
  rw [← H.account x]
  exact le_add_of_nonneg_left (div_nonneg (H.fix.pos _).le (exp_pos _).le)

lemma interior {x} (hx : |x| ≤ a*ℓ) :
    1/2 ≤ ∑ n ∈ terms ℓ, charge (t ℓ) c (root w) x n := by
  let v := t ℓ + 2*x
  have hv : v ∈ Set.Icc (5*ℓ) (7*ℓ) := by
    unfold v t
    rw [abs_le] at hx
    constructor <;> linarith [mul_le_mul_of_nonneg_right H.toRoom.a_le H.toRoom.pos.le, H.high]
  have e : roof a b ℓ x = b * v := by
    rw [roof,cut,max_eq_right (sub_nonpos.mpr hx),mul_zero,sub_zero]
  obtain ⟨s,hn,weight⟩ := H.unit v hv
  have ratio : 4 * (w x / exp (roof a b ℓ x))^2 ≤ 1 := calc
    _ = (4 * exp (slope a - 2*b*v)) * ((w x)^2 * exp (-slope a)) := by
      rw [e, div_pow, exp_sub, show 2*b*v=b*v+b*v by ring, exp_add, exp_neg]
      field_simp
    _ ≤ energy c s * ((w x)^2 * exp (-slope a)) :=
      mul_le_mul_of_nonneg_right weight (by positivity)
    _ ≤ ∑ n ∈ s, charge (t ℓ) c (root w) x n := by
      rw [energy,sum_mul]
      refine sum_le_sum fun n hns => ?_
      let y := log n - t ℓ - x
      have d : |x-y| ≤ 1 := by
        rw [abs_sub_comm, show y-x=log n-v by unfold y v; ring]
        exact (hn n hns).2
      have low : w x * exp (-slope a) ≤ w y := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀' (exp_pos _)]

        exact (H.modulus x y).trans (mul_le_mul_of_nonneg_right (exp_monotone
          (mul_le_of_le_one_right H.toRoom.slope_pos.le d)) (H.fix.pos y).le)
      rw [H.value,mul_assoc,pow_two (w x),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low (H.fix.pos x).le) (sq_nonneg _)
    _ ≤ 1 := H.upper x (fun n h => (hn n h).1)
  nlinarith [H.account x]

end Solution
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
