module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.OfScientific

/-!
# Small real trig box estimates

`trigbox` tactic for interval arithmetic on real expressions with trig & hyperbolic
functions. Used for strict mismatches in the rays on the meridian plane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox

set_option autoImplicit false

@[expose] public section

open Real

def Q : ℕ := 100000000000000000

def pol (s : ℤ) (r : ℕ) (x : ℤ) : ℕ → ℤ
| 0 => 0
| n+1 => pol s r x n +
    s^n * x^(2*n+r) *
      ↑((Nat.factorial 31 / Nat.factorial (2*n+r)) * Q^(31-(2*n+r)))

def ap (s : ℤ) (r : ℕ) (x : ℤ) : ℤ :=
  pol s r x 16 / ↑(Nat.factorial 31 * Q^30)

noncomputable section
open scoped KArith RealLinear

private lemma Qp : 0 < (Q : ℝ) := by norm_num [Q]

private lemma major (k : ℕ) :
    (3:ℝ)^(k+32) / ↑(k+32).factorial ≤ (1/2)^k / (2*Q) := by
  induction k with
  | zero =>
    rw [show Nat.factorial (0+32) = 263130836933693530167218012160000000 from rfl]
    norm_num [Q]
  | succ k ih =>
    rw [show k+1+32 = (k+32)+1 from rfl, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        pow_succ, mul_comm (_^_) 3, mul_div_mul_comm]
    have : (3:ℝ)/((k:ℝ)+32+1) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      karith [Nat.cast_nonneg (α := ℝ) k]
    have h := mul_le_mul this ih (by positivity) (by positivity)
    rwa [pow_succ' _ k, mul_div_assoc]

private lemma tail {s : ℤ} (hs : |(s:ℝ)| = 1) (r : ℕ) {x y : ℝ} (hx : |x| ≤ 3)
    (hy : HasSum (fun n => (s:ℝ)^n * x^(2*n+r) / ↑(2*n+r).factorial) y) :
    |y - ∑ n ∈ Finset.range 16, (s:ℝ)^n * x^(2*n+r) / ↑(2*n+r).factorial| ≤ 1/Q := by
  rw [← Real.norm_eq_abs, show (1:ℝ)/Q = 2/(2*Q) by norm_num [Q]]
  apply ((hasSum_nat_add_iff' 16).mpr hy).norm_le_of_bounded (hasSum_geometric_two.div_const _)
  intro i
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, hs, one_pow, one_mul,
    abs_pow, Nat.abs_cast,
    show 2*(i+16)+r = 2*i+r+32 by omega]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)).trans
  apply (major _).trans
  exact div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by positivity)

private lemma poly (s : ℤ) (r : ℕ) (hr : r ≤ 1) (x : ℤ) (k : ℕ) (hk : k ≤ 16) :
    (pol s r x k : ℝ) / (↑(Nat.factorial 31) * (Q:ℝ)^31) =
      ∑ n ∈ Finset.range k, (s:ℝ)^n * ((x:ℝ)/Q)^(2*n+r) / ↑(2*n+r).factorial := by
  induction k with
  | zero => simp [pol]
  | succ k ih =>
    rw [pol, Int.cast_add, add_div, ih (by omega), Finset.sum_range_succ]
    congr 1
    have qm := Qp.ne'
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity),
        pow_sub₀ _ qm, div_pow]
    · field_simp
    · omega

private lemma edivr (a b : ℤ) (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ↑(a/b)+1 := by
  have : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ this, div_le_iff₀ this]
  exact_mod_cast And.intro (Int.ediv_mul_le a hb.ne') (Int.lt_ediv_add_one_mul_self a hb).le

def pt (i : ℤ) := (i:ℝ) / Q

def Box (x : ℝ) (l u : ℤ) : Prop := pt l ≤ x ∧ x ≤ pt u

private lemma ap_spec {s : ℤ} {r : ℕ} (x : ℤ) (hx : |pt x| ≤ 3)
    (hs : |(s:ℝ)| = 1) (hr : r ≤ 1)
    {y : ℝ} (hy : HasSum (fun n => (s:ℝ)^n * (pt x)^(2*n+r) / ↑(2*n+r).factorial) y)
    : Box y (ap s r x - 1) (ap s r x + 2) := by
  have t := abs_le.mp (tail hs r hx hy)
  unfold pt at t
  rw [← poly s r hr x _ le_rfl, show (Q:ℝ)^31 = Q^30 * Q from pow_succ _ 30,
      ← mul_assoc, ← div_div] at t
  let d := Nat.factorial 31 * Q^30
  have h := edivr (pol s r x 16) (d:ℤ) (by unfold d Q; positivity)
  change (↑(ap s r x) : ℝ) ≤ _ ∧ _ ≤ (↑(ap s r x) : ℝ) + 1 at h
  push_cast [d] at h
  unfold Box pt
  push_cast
  have q := div_le_div_of_nonneg_right h.1 Qp.le
  have q' := div_le_div_of_nonneg_right h.2 Qp.le
  constructor <;> karith [t,q,q']

private lemma pt_le {i j : ℤ} : pt i ≤ pt j ↔ i ≤ j := by
  simp [pt, div_le_div_iff_of_pos_right Qp]

private lemma pt_neg (i : ℤ) : pt (-i) = - pt i := by simp [pt, neg_div]
private lemma pt_add (i j : ℤ) : pt (i+j) = pt i + pt j := by simp [pt, add_div]
private lemma pt_zero : pt 0 = 0 := by simp [pt]

variable (x : ℝ) (a b : ℤ) (hx : Box x a b) (y : ℝ) (c d : ℤ) (hy : Box y c d)
include hx hy in
lemma le_done (h : decide (b ≤ c) = true) : x ≤ y :=
  hx.2.trans ((pt_le.mpr (of_decide_eq_true h)).trans hy.1)

include hx hy in
lemma lt_done (h : decide (b < c) = true) : x < y :=
  lt_of_le_of_lt hx.2 (lt_of_lt_of_le (lt_of_not_ge <| by
    rw [pt_le]; exact (of_decide_eq_true h).not_ge) hy.1)

include hx in
lemma conflict (h : decide (b < a) = true) (P : Prop) : P :=
  False.elim ((of_decide_eq_true h).not_ge (pt_le.mp (hx.1.trans hx.2)))

include hx hy in
lemma feed (z : ℝ) (h : z ∈ Set.Icc x y) : Box z a d :=
  ⟨hx.1.trans h.1, h.2.trans hy.2⟩

lemma branches (x : ℝ) (a b : ℤ) (h : Box x a b) (m : ℤ) (P : Prop)
    (h' : Box x a m → P) (h'' : Box x m b → P) : P := by
  rcases le_total x (pt m) with f|f
  · exact h' ⟨h.1, f⟩
  · exact h'' ⟨f, h.2⟩

include hx in
lemma neg : Box (-x) (-b) (-a) := by
  rwa [Box, pt_neg, pt_neg, neg_le_neg_iff, neg_le_neg_iff, and_comm]

include hx hy in
lemma add : Box (x+y) (a+c) (b+d) := by
  rw [Box, pt_add, pt_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

include hx hy in
lemma sub : Box (x-y) (a + -d) (b + -c) :=
  (sub_eq_add_neg x y).symm ▸ add x a b hx _ _ _ (neg y c d hy)

include hx in
lemma abs_box : Box (|x|) (max 0 (max a (-b))) (max (-a) b) := by
  have mx (i j) : pt (max i j) = max (pt i) (pt j) := by
    rcases le_total i j with h|h
    · rw [max_eq_right h, max_eq_right (pt_le.mpr h)]
    · rw [max_eq_left h, max_eq_left (pt_le.mpr h)]
  unfold Box at *
  rw [mx,mx,mx,pt_neg,pt_neg,pt_zero]
  rlinear [hx]

include hx in
private lemma mul_corner (z : ℝ) (l u : ℤ) (ha : Box (pt a * z) l u)
    (hb : Box (pt b * z) l u) : Box (x*z) l u :=
  (le_total 0 z).elim
    (fun h => ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩)
    (fun h => ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩)

private lemma corner_iff (i j k : ℤ) :
    (pt k ≤ pt i * pt j ↔ k*Q ≤ i*j) ∧ (pt i * pt j ≤ pt k ↔ i*j ≤ k*Q) := by
  unfold pt
  rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right Qp,
    div_le_div_iff_of_pos_right Qp, le_div_iff₀ Qp, div_le_iff₀ Qp]
  exact_mod_cast And.intro Iff.rfl Iff.rfl

include hx hy in
lemma mul (l u : ℤ) (h : decide (
    (l*Q ≤ c*a ∧ c*a ≤ u*Q) ∧
    (l*Q ≤ c*b ∧ c*b ≤ u*Q) ∧
    (l*Q ≤ d*a ∧ d*a ≤ u*Q) ∧
    (l*Q ≤ d*b ∧ d*b ≤ u*Q)) = true) :
    Box (x*y) l u := by
  obtain ⟨_,_,_,_⟩ := of_decide_eq_true h
  apply mul_corner x a b hx
  all_goals
    rw [mul_comm]
    apply mul_corner y c d hy
    all_goals
      rw [Box, (corner_iff ..).1, (corner_iff ..).2]
      assumption

include hx in
lemma inv (l u : ℤ) (h : decide (
    (0 < a ∧ l*b ≤ (Q:ℤ)*Q ∧ (Q:ℤ)*Q ≤ u*a) ∨
    (b < 0 ∧ (Q:ℤ)*Q ≤ l*b ∧ u*a ≤ (Q:ℤ)*Q)) = true) : Box x⁻¹ l u := by
  have o : pt (Q:ℤ) = 1 := by simp [pt, Qp.ne']
  rcases of_decide_eq_true h with ⟨a0,p,q⟩|⟨b0,p,q⟩
  · have s : 0 < pt a := div_pos (by exact_mod_cast a0) Qp
    have t := s.trans_le hx.1; have v := t.trans_le hx.2
    refine ⟨le_trans ?_ (inv_anti₀ t hx.2), (inv_anti₀ s hx.1).trans ?_⟩
    · rwa [← one_div, le_div_iff₀ v, ← o, (corner_iff ..).2]
    · rwa [← one_div, div_le_iff₀ s, ← o, (corner_iff ..).1]
  · have s : pt b < 0 := div_neg_of_neg_of_pos (by exact_mod_cast b0) Qp
    have t := hx.2.trans_lt s; have v := hx.1.trans_lt t
    refine ⟨le_trans ?_ ((inv_le_inv_of_neg s t).mpr hx.2), ((inv_le_inv_of_neg t v).mpr hx.1).trans ?_⟩
    · rwa [← one_div, le_div_iff_of_neg s, ← o, (corner_iff ..).1]
    · rwa [← one_div, div_le_iff_of_neg v, ← o, (corner_iff ..).2]

include hx in
lemma sqrt_box (l u : ℤ)
    (h : decide ((l ≤ 0 ∨ l*l ≤ a*Q) ∧ 0 ≤ u ∧ b*Q ≤ u*u) = true) :
    Box (Real.sqrt x) l u := by
  obtain ⟨p,q,r⟩ := of_decide_eq_true h
  refine ⟨?_, Real.sqrt_le_iff.mpr ⟨by rwa [← pt_zero, pt_le],
    by rw [sq]; exact hx.2.trans ((corner_iff ..).1.mpr r)⟩⟩
  rcases p with p|p
  · exact le_trans (by rwa [← pt_zero, pt_le]) (Real.sqrt_nonneg x)
  · apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact ((corner_iff ..).2.mpr p).trans hx.1

lemma pi_box : Box π 314159265358979323 314159265358979324 :=
  ⟨le_trans (by norm_num [pt,Q]) pi_gt_d20.le, pi_lt_d20.le.trans (by norm_num [pt,Q])⟩

lemma nat_box (n : ℕ) : Box (n:ℝ) (n*Q) (n*Q) := by
  simp [Box, pt, Qp.ne']

lemma zero_box : Box 0 0 0 := by simp [Box, pt_zero]
lemma one_box : Box 1 Q Q := by simp [Box, pt, Qp.ne']

lemma sci_box (m e : ℕ) (l u : ℤ)
    (h : decide (l*10^e ≤ m*(Q:ℤ) ∧ m*(Q:ℤ) ≤ u*10^e) = true) :
    Box (OfScientific.ofScientific m true e) l u := by
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def, ite_eq_left rfl]
  change Box ((m:ℝ) / 10^e) l u
  rw [Box, pt, pt, div_le_div_iff₀ Qp (by positivity), div_le_div_iff₀ (by positivity) Qp]
  exact_mod_cast of_decide_eq_true h

lemma sci'_box (m e : ℕ) :
    Box (OfScientific.ofScientific m false e) (↑(m*10^e)*Q) (↑(m*10^e)*Q) := by
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def, ite_eq_right Bool.false_ne_true]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using! nat_box (m*10^e)

/-! Aliases used for building proof terms. -/

def abs' (x : ℝ) := |x|
def inv' (x : ℝ) := x⁻¹
def pow' (x : ℝ) (n : ℕ) := x^n

lemma div_box (x y : ℝ) (a b : ℤ) (h : Box (x * y⁻¹) a b) : Box (x / y) a b := by
  rwa [div_eq_mul_inv]

lemma pow_zero_box (x : ℝ) : Box (x^0) Q Q := by rw [pow_zero]; exact one_box

lemma pow_one_box (x : ℝ) (a b : ℤ) (h : Box x a b) : Box (x^1) a b := by rwa [pow_one]

lemma pow_add_box (x : ℝ) (m n : ℕ) (a b : ℤ) (h : Box (x^m * x^n) a b) :
    Box (x^(m+n)) a b := by rwa [pow_add]

lemma sq_abs_box (x : ℝ) (a b : ℤ) (h : Box (|x| * |x|) a b) : Box (x^2) a b := by
  rwa [← sq_abs, sq]

def triple : ℤ := 300000000000000000
def half : ℤ := 157079632679489661

private lemma triple_box {i : ℤ} (h : -triple ≤ i ∧ i ≤ triple) :
    |pt i| ≤ 3 := by
  rw [← show pt triple = 3 by norm_num [pt,Q,triple], abs_le,
    ← pt_neg, pt_le, pt_le]
  exact h

private lemma half_box {i : ℤ} (h : -half ≤ i ∧ i ≤ half) :
    -(π/2) ≤ pt i ∧ pt i ≤ π/2 := by
  have : pt half ≤ π/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right pi_gt_d20.le (by positivity))
    norm_num [half,pt,Q]
  exact ⟨(neg_le_neg this).trans (by rw [← pt_neg, pt_le]; exact h.1),
    (pt_le.mpr h.2).trans this⟩

private lemma sin_pt (i : ℤ) (h : -half ≤ i ∧ i ≤ half) :
    Box (sin (pt i)) (ap (-1) 1 i - 1) (ap (-1) 1 i + 2) :=
  ap_spec i (triple_box (by unfold half triple at *; omega)) (by norm_num) le_rfl
    (by simpa using hasSum_sin (pt i))

include hx in
lemma sin_box (h : decide (-half ≤ a ∧ b ≤ half) = true) :
    Box (sin x) (ap (-1) 1 a - 1) (ap (-1) 1 b + 2) := by
  have hab := pt_le.mp (hx.1.trans hx.2)
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  have la := (half_box ⟨ha,hab.trans hb⟩).1
  have ub := (half_box ⟨ha.trans hab,hb⟩).2
  exact ⟨(sin_pt a ⟨ha,hab.trans hb⟩).1.trans
      (sin_le_sin_of_le_of_le_pi_div_two la (hx.2.trans ub) hx.1),
    (sin_le_sin_of_le_of_le_pi_div_two (la.trans hx.1) ub hx.2).trans
      (sin_pt b ⟨ha.trans hab,hb⟩).2⟩

lemma cos_box (x : ℝ) (a b : ℤ) (hx : Box (|x|) a b) (h : decide (0 ≤ a ∧ b ≤ triple) = true) :
    Box (cos x) (ap (-1) 0 b - 1) (ap (-1) 0 a + 2) := by
  rw [← cos_abs]
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  have hab := pt_le.mp (hx.1.trans hx.2)
  have ha' : -triple ≤ a := le_trans (by decide) ha
  have aux (i : ℤ) (h : -triple ≤ i ∧ i ≤ triple) :
      Box (cos (pt i)) (ap (-1) 0 i - 1) (ap (-1) 0 i + 2) :=
    ap_spec i (triple_box h) (by norm_num) (by decide) (by simpa using hasSum_cos (pt i))
  have ub := (le_of_abs_le (triple_box ⟨ha'.trans hab,hb⟩)).trans pi_gt_three.le
  exact ⟨(aux b (by omega)).1.trans (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) ub hx.2),
    (cos_le_cos_of_nonneg_of_le_pi (by rwa [← pt_zero, pt_le]) (hx.2.trans ub) hx.1).trans
      (aux a (by omega)).2⟩

include hx in
lemma sinh_box (h : decide (-triple ≤ a ∧ b ≤ triple) = true) :
    Box (sinh x) (ap 1 1 a - 1) (ap 1 1 b + 2) := by
  obtain ⟨_,_⟩ := of_decide_eq_true h
  have hab := pt_le.mp (hx.1.trans hx.2)
  have aux (i : ℤ) (h : -triple ≤ i ∧ i ≤ triple) :
      Box (sinh (pt i)) (ap 1 1 i - 1) (ap 1 1 i + 2) :=
    ap_spec i (triple_box h) (by norm_num) le_rfl (by simpa using hasSum_sinh (pt i))
  exact ⟨(aux a (by omega)).1.trans (sinh_le_sinh.mpr hx.1),
    (sinh_le_sinh.mpr hx.2).trans (aux b (by omega)).2⟩

lemma cosh_box (x : ℝ) (a b : ℤ) (hx : Box (|x|) a b) (h : decide (0 ≤ a ∧ b ≤ triple) = true) :
    Box (cosh x) (ap 1 0 a - 1) (ap 1 0 b + 2) := by
  obtain ⟨ha,_⟩ := of_decide_eq_true h
  have hab := pt_le.mp (hx.1.trans hx.2)
  have ha' : -triple ≤ a := le_trans (by decide) ha
  have aux (i : ℤ) (h : -triple ≤ i ∧ i ≤ triple) :
      Box (cosh (pt i)) (ap 1 0 i - 1) (ap 1 0 i + 2) :=
    ap_spec i (triple_box h) (by norm_num) (by decide) (by simpa using hasSum_cosh (pt i))
  have al : 0 ≤ pt a := by rwa [← pt_zero, pt_le]
  exact ⟨(aux a (by omega)).1.trans (cosh_le_cosh.mpr (by rw [abs_of_nonneg al]; exact hx.1)),
    (cosh_le_cosh.mpr (hx.2.trans (le_abs_self _))).trans (aux b (by omega)).2⟩

include hx in
lemma asin_box (l u : ℤ) (h : decide ((-half ≤ l ∧ l ≤ half) ∧ (-half ≤ u ∧ u ≤ half) ∧
    ap (-1) 1 l + 2 ≤ a ∧ b ≤ ap (-1) 1 u - 1) = true) : Box (arcsin x) l u := by
  obtain ⟨L,U,p,q⟩ := of_decide_eq_true h
  rw [Box, ← arcsin_sin (half_box L).1 (half_box L).2, ← arcsin_sin (half_box U).1 (half_box U).2]
  exact ⟨monotone_arcsin ((sin_pt l L).2.trans ((pt_le.mpr p).trans hx.1)),
    monotone_arcsin (hx.2.trans ((pt_le.mpr q).trans (sin_pt u U).1))⟩

def half' (x : ℝ) := x / 2
def twice' (x : ℝ) := x + x

include hx in
lemma half_box' : Box (half' x) (a/2) (-((-b)/2)) := by
  rw [Box,half',pt_neg]
  have aux (i : ℤ) : pt (i/2) ≤ pt i / 2 := by
    rw [pt,pt, div_right_comm]
    exact div_le_div_of_nonneg_right (by simpa using (edivr i 2 (by decide)).1) Qp.le
  have h := aux (-b)
  rw [pt_neg] at h
  rlinear [aux a, h, hx.1, hx.2]

lemma sin_wide (x : ℝ) (a b : ℤ)
    (h : Box (twice' (sin (half' x)) * cos (half' x)) a b) : Box (sin x) a b := by
  rw [← mul_div_cancel_left₀ x (two_ne_zero' ℝ), mul_div_assoc, sin_two_mul, two_mul]
  exact h

end

/-! ## Tactic -/

open Lean Meta Elab Tactic

meta section

structure Cert where
  x : Expr
  lo : Int
  hi : Int
  pf : Expr

def Cert.bounds (a : Cert) : Array Expr := #[toExpr a.lo, toExpr a.hi, a.pf]
def Cert.args (a : Cert) : Array Expr := #[a.x] ++ a.bounds

-- Copies for evaluation by the tactic.

def q : Int := 100000000000000000
def hp : Int := 157079632679489661

-- Unroll precomputed coefficients? interpreted speed. ap O(n²+pow). cache coefficients in array.

def coeffs (r : Nat) : Array Int :=
  Array.ofFn fun n : Fin 16 =>
    let d := 2*n.val + r
    ↑(Nat.factorial 31 / Nat.factorial d) * q^(31-d)

def evenCoeffs := coeffs 0
def oddCoeffs := coeffs 1
def denom : Int := ↑(Nat.factorial 31) * q^30

def apm (s : Int) (r : Nat) (x : Int) : Int :=
  let z := s*x*x
  let p := (if r == 0 then evenCoeffs else oddCoeffs).foldr (fun c a => c + z*a) 0
  (x^r*p)/denom

def ceildiv (a b : Int) : Int := -((-a)/b)

def reflT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def cert (n : Name) (x : Expr) (lo hi : Int) (args : Array Expr) : Cert :=
  ⟨x,lo,hi,mkAppN (mkConst n) args⟩

def certChecked (n : Name) (x : Expr) (args : Array Expr) (lo hi : Int) : Cert :=
  cert n x lo hi (args ++ #[toExpr lo, toExpr hi, reflT])

def absolute (x : Expr) (a : Cert) : Cert :=
  cert ``abs_box x (max 0 (max a.lo (-a.hi))) (max (-a.lo) a.hi) a.args

def product (x : Expr) (a b : Cert) : Cert :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  certChecked ``mul x (a.args ++ b.args)
    (min (min ll lh) (min hl hh) / q)
    (ceildiv (max (max ll lh) (max hl hh)) q)

def reciprocal (x : Expr) (a : Cert) : MetaM Cert := do
  if 0 < a.lo then
    return certChecked ``inv x a.args (q*q/a.hi) (ceildiv (q*q) a.lo)
  if a.hi < 0 then
    return certChecked ``inv x a.args (-(q*q) / (-a.hi)) (ceildiv (-(q*q)) (-a.lo))
  throwError "divisor may be zero: {a.x}"

def powersAux (a : Cert) (n : Nat) : Cert := Id.run do
  if n == 0 then
    return cert ``pow_zero_box (mkApp2 (mkConst ``pow') a.x (mkNatLit 0)) q q #[a.x]
  let mut i := 1
  let xt (i : Nat) := mkApp2 (mkConst ``pow') a.x (mkNatLit i)
  let one := cert ``pow_one_box (xt 1) a.lo a.hi a.args
  let mut c := one
  if n ≥ 2 then
    let b := absolute (mkApp (mkConst ``abs') a.x) a
    let v := product a.x b b
    c := cert ``sq_abs_box (xt 2) v.lo v.hi (#[a.x] ++ v.bounds)
    i := 2
    let two := c
    for _ in [:n] do
      if i == n then break
      let j := min 2 (n-i)
      let v := product a.x c (if j == 1 then one else two)
      c := cert ``pow_add_box (xt (i+j)) v.lo v.hi
        (#[a.x,mkNatLit i,mkNatLit j] ++ v.bounds)
      i := i+j
  return c

def root (x : Expr) (a : Cert) : Cert :=
  let n := Nat.sqrt (a.lo*q).toNat
  let v := (a.hi*q).toNat
  let m := Nat.sqrt v
  certChecked ``sqrt_box x a.args n (if m*m == v then m else m+1)

def checkTriple (a : Cert) : MetaM Unit :=
  unless -(3*q) ≤ a.lo && a.hi ≤ 3*q do
    throwError "trig argument range must be within [-3,3]: {a.x}"

def cosine (x : Expr) (a : Cert) : Cert :=
  let b := absolute a.x a
  cert ``cos_box x (apm (-1) 0 b.hi - 1) (apm (-1) 0 b.lo + 2) (b.args.push reflT)

def sineCore (x : Expr) (a : Cert) : Cert :=
  cert ``sin_box x (apm (-1) 1 a.lo - 1) (apm (-1) 1 a.hi + 2) (a.args.push reflT)

def sine (x : Expr) (a : Cert) : Cert :=
  if -hp ≤ a.lo && a.hi ≤ hp then
    sineCore x a
  else
    let b := cert ``half_box' (mkApp (mkConst ``half') a.x) (a.lo/2) (ceildiv a.hi 2) a.args
    let s := sineCore (mkApp (mkConst ``sin) b.x) b
    let t := cert ``add (mkApp (mkConst ``twice') s.x) (s.lo+s.lo) (s.hi+s.hi) (s.args ++ s.args)
    let c := cosine (mkApp (mkConst ``cos) b.x) b
    let v := product x t c
    cert ``sin_wide x v.lo v.hi (#[a.x] ++ v.bounds)

def bisectSin (target : Int) : Int := Id.run do
  let mut l := -hp
  let mut u := hp + 1
  for _ in [:60] do
    let m := (l+u)/2
    if apm (-1) 1 m ≤ target then l := m else u := m
  return l

def arcsine (x : Expr) (a : Cert) : MetaM Cert := do
  let l := bisectSin (a.lo - 2)
  let u := bisectSin a.hi + 1
  unless -hp ≤ l && l ≤ hp && -hp ≤ u && u ≤ hp &&
      apm (-1) 1 l + 2 ≤ a.lo && a.hi ≤ apm (-1) 1 u - 1 do
    throwError "arcsin argument range must be within (-1,1) with margin: {a.x}"
  return certChecked ``asin_box x a.args l u

def numeral (x : Expr) (n : Nat) : Cert :=
  if n == 0 then cert ``zero_box x 0 0 #[]
  else if n == 1 then cert ``one_box x q q #[]
  else cert ``nat_box x (n*q) (n*q) #[mkNatLit n]

def needNat (x : Expr) : MetaM Nat := do
  if let some n ← getNatValue? x then return n
  throwError "expected natural literal: {x}"

abbrev EvalM := StateT (Std.HashMap Expr Cert) MetaM

partial def evalBox (hs : Array Cert) (xe : Expr) : EvalM Cert := do
  let x := xe.consumeMData.headBeta
  if let some a := (← get)[x]? then return a
  for a in hs do
    let v := a.x.consumeMData.headBeta
    if v == x then return a
    if v.getAppFn == x.getAppFn && (← withImplicit <| isDefEq v x) then
      return a
  let ans ← core x
  if ans.lo.natAbs.log2 > 4096 || ans.hi.natAbs.log2 > 4096 then
    throwError "estimate too large"
  modify (·.insert x ans)
  return ans
where core (x : Expr) : EvalM Cert := do
  match_expr x with
  | OfNat.ofNat _ n _ => return numeral x (← needNat n)
  | OfScientific.ofScientific _ _ m s e =>
    let m ← needNat m
    let e ← needNat e
    if e > 256 then throwError "decimal exponent too large"
    let args := #[mkNatLit m,mkNatLit e]
    if s.isConstOf ``Bool.true then
      return certChecked ``sci_box x args (m*q/10^e) (ceildiv (m*q) (10^e))
    if s.isConstOf ``Bool.false then
      return cert ``sci'_box x (m*10^e*q) (m*10^e*q) args
    throwError "expected decimal: {x}"
  | Real.pi => return cert ``pi_box x 314159265358979323 314159265358979324 #[]
  | Neg.neg _ _ v =>
    let a ← evalBox hs v
    return cert ``neg x (-a.hi) (-a.lo) a.args
  | abs _ _ _ v => return absolute x (← evalBox hs v)
  | Real.sqrt v => return root x (← evalBox hs v)
  | Inv.inv _ _ v => reciprocal x (← evalBox hs v)
  | HAdd.hAdd _ _ _ _ u v =>
    let a ← evalBox hs u
    let b ← evalBox hs v
    return cert ``add x (a.lo+b.lo) (a.hi+b.hi) (a.args ++ b.args)
  | HSub.hSub _ _ _ _ u v =>
    let a ← evalBox hs u
    let b ← evalBox hs v
    return cert ``sub x (a.lo-b.hi) (a.hi-b.lo) (a.args ++ b.args)
  | HMul.hMul _ _ _ _ u v =>
    return product x (← evalBox hs u) (← evalBox hs v)
  | HDiv.hDiv _ _ _ _ u v =>
    let i ← reciprocal (mkApp (mkConst ``inv') v) (← evalBox hs v)
    let a := product x (← evalBox hs u) i
    return cert ``div_box x a.lo a.hi (#[u,v] ++ a.bounds)
  | HPow.hPow _ _ _ _ u v =>
    let n ← needNat v
    if n > 32 then throwError "exponent too large"
    return { powersAux (← evalBox hs u) n with x }
  | Real.sin v =>
    let a ← evalBox hs v
    checkTriple a
    return sine x a
  | Real.cos v =>
    let a ← evalBox hs v
    checkTriple a
    return cosine x a
  | Real.sinh v =>
    let a ← evalBox hs v
    checkTriple a
    return cert ``sinh_box x (apm 1 1 a.lo - 1) (apm 1 1 a.hi + 2) (a.args.push reflT)
  | Real.cosh v =>
    let a ← evalBox hs v
    checkTriple a
    let b := absolute v a
    return cert ``cosh_box x (apm 1 0 b.lo - 1) (apm 1 0 b.hi + 2) (b.args.push reflT)
  | Real.arcsin v => arcsine x (← evalBox hs v)
  | _ => throwError "unrecognized atom: {x}"

def cmp? (p : Expr) : Option (Bool × Expr × Expr) :=
  (match_expr p.consumeMData with
  | LE.le _ _ a b => some (false,a,b)
  | LT.lt _ _ a b => some (true,a,b)
  | GE.ge _ _ a b => some (false,b,a)
  | GT.gt _ _ a b => some (true,b,a)
  | _ => none)

def addHint (hs : Array Cert) (h : Expr) : MetaM (Array Cert) := do
  let tp ← instantiateMVars (← whnf (← inferType h))
  let some (p,r) := tp.and? | throwError "expected Icc membership hint"
  let some (false,l,x) := cmp? p | throwError "expected closed lower bound"
  let some (false,_,u) := cmp? r | throwError "expected closed upper bound"
  let a ← (evalBox hs l).run' {}
  let b ← (evalBox hs u).run' {}
  return hs.push (cert ``feed x a.lo b.hi (a.args ++ b.args ++ #[x,h]))

partial def direct (hs : Array Cert) (p : Expr) : EvalM Expr := do
  if let some (strict,x,y) := cmp? p then
    let a ← evalBox hs x
    let b ← evalBox hs y
    if (decide (a.hi < b.lo) || (!strict && a.hi == b.lo)) then
      let n := if strict then ``lt_done else ``le_done
      return mkAppN (mkConst n) (a.args ++ b.args ++ #[reflT])
    throwError "bounds insufficient (lhs upper {a.hi}, rhs lower {b.lo}; units 10^-17): {p}"
  if let some (l,r) := (← whnf p).and? then
    return mkApp4 (mkConst ``And.intro) l r (← direct hs l) (← direct hs r)
  throwError "unsupported goal: {p}"

partial def search (hs : Array Cert) (p : Expr) (depth : Nat) : MetaM Expr := do
  for a in hs do
    if a.hi < a.lo then return mkAppN (mkConst ``conflict) (a.args ++ #[reflT,p])
  try (direct hs p).run' {}
  catch err =>
    if depth == 0 then throw err
    let mut best := 0
    let mut w : Int := 1
    for i in [:hs.size] do
      let some a := hs[i]? | continue
      if a.hi-a.lo > w then
        w := a.hi-a.lo
        best := i
    if w == 1 then throw err
    let some a := hs[best]? | throw err
    let m := (a.lo+a.hi)/2
    let branch (l u : Int) (i : Nat) : MetaM Expr := do
      let t := mkApp3 (mkConst ``Box) a.x (toExpr l) (toExpr u)
      withLocalDeclD `h t fun h => do
        let pf ← search (hs.set! i ⟨a.x,l,u,h⟩) p (depth-1)
        mkLambdaFVars #[h] pf
    return mkAppN (mkConst ``branches)
      (a.args ++ #[toExpr m,p,← branch a.lo m best,← branch m a.hi best])

/-- Real interval arithmetic with decimals, +, -, *, /, literal natural powers through
32, |·|, sqrt, pi, sin, cos, sinh, cosh, arcsin. Arguments to trig in [-3,3],
arcsin in (-1,1) away from edges. Absolute fixed-point grid `1e-17`; rounds outward.
Syntax: `trigbox`, `trigbox [h,...]`, optionally `trigbox 3 [h,...]` to allow bisection
(limited depth, splits widest hint). Avoid excessive splits. Goal ≤, <, ≥, >, Icc
membership, or conjunction. Hints must be `x ∈ Set.Icc l u` (or corresponding
conjunction), match expressions with the same head; l,u may use earlier hints. Unfold custom definitions
beforehand. Use on concrete goals without metavariables. -/
scoped syntax "trigbox" (ppSpace num)? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| trigbox $[$d:num]? $[[$hs,*]]?) => do
    closeMainGoalUsing `trigbox fun p _ => do
      let mut hints := #[]
      if let some ts := hs then
        for t in ts.getElems do
          hints ← addHint hints (← instantiateMVars (← elabTerm t none))
      search hints (← instantiateMVars p) ((d.map (·.getNat)).getD 0)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox
