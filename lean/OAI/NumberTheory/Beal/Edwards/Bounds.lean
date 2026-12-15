module

public import OAI.NumberTheory.Beal.Edwards.Klein

import OAI.NumberTheory.Beal.Tactic.PackedRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds over the reals (see Form for context/credits)

First, uniform bounds on the forms in terms of the Euclidean norm. For some
idea of how the positivity certificates in `angular` were obtained, put

  d = (u² + v²)², t = uv(u²+uv-v²).

Several key forms are homogeneous polynomials in d and t. Consequently they
can be bounded by univariate methods, with t/d in [-3/19,9/22].
The certificates use expansion in the Bernstein basis there (or on one of
the subintervals cut out by 1/5), after removing some even-powered factors.
For example: Z = -1728 t (d² - td - t²), so one can factor (d-3t)² out of
320 d³ + Z and expand the remaining degree-one polynomial in the basis
{19t + 3d, 9d - 22t}.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

def dot (P Q : Point) : ℝ := P.u * Q.u + P.v * Q.v

/-- Squared norm -/
def N (P : Point) : ℝ := dot P P

def quarterTurn (P : Point) : Point := ⟨-P.v, P.u⟩

lemma N_nonneg (P : Point) : 0 ≤ N P := by
  simpa only [N, dot, sq] using add_nonneg (sq_nonneg P.u) (sq_nonneg P.v)

lemma gram (P Q : Point) :
    N P * N Q = det P Q ^ 2 + dot P Q ^ 2 := by
  unfold N dot det
  packed_ring

lemma det_sq_le (P Q : Point) : det P Q ^ 2 ≤ N P * N Q := by
  rw [gram]
  exact le_add_of_nonneg_right (sq_nonneg _)

structure Angular (P : Point) : Prop where
  z_le : |Z P| ≤ 320 * N P ^ 6
  y_le : |Y P| ≤ 20736 * N P ^ 10
  lower : 256 * N P ^ 6 ≤ -Z P ∨ 10000 * N P ^ 10 ≤ -Y P
  b_le : polarCoeff1 P (quarterTurn P) ^ 2 ≤ (144 * N P ^ 6)^2
  c_le : (6 * polarCoeff2 P (quarterTurn P)) ^ 2 ≤ Z P ^ 2

private lemma cert (k w : ℝ) {x y : ℝ} (hk : 0 < k) (hw : 0 ≤ w)
    (e : k * (y - x) = w) : x ≤ y :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (e.symm ▸ hw) hk)

lemma angular (P : Point) : Angular P := by
  let e := P.u^2 - P.v^2
  let f := P.u * P.v
  let d := N P ^ 2
  let t := f * (e + f)
  let a := 19*t + 3*d
  let b := 9*d - 22*t
  let c := d - 5*t
  have ha : 0 ≤ a :=
    cert 12 ((6*e + 19*f)^2 + 11*f^2) (by positivity) (by positivity)
      (by dsimp only [a, t, d, e, f, N, dot]; packed_ring)
  have hb : 0 ≤ b :=
    cert 9 ((9*e - 11*f)^2 + 5*f^2) (by positivity) (by positivity)
      (by dsimp only [b, t, d, e, f, N, dot]; packed_ring)

  constructor
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 237
        (64 * (137*a + 86*b) * (d-3*t)^2) (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; packed_ring)
    · exact cert 13312053
        (64 * (103055*a^3 + 312090*a^2*b + 154932*a*b^2 + 1166*b^3))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Z]; packed_ring)
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact cert 493039
        (768 * (108622*a^3 + 182493*a^2*b + 174984*a*b^2 + 99979*b^3) * t^2)
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; packed_ring)
    · exact cert 9231169197
        (256 * (1508882*a^5 + 35592295*a^4*b + 71581880*a^3*b^2 +
          66103520*a^2*b^3 + 32494630*a*b^4 + 4052387*b^5))
        (by positivity) (by positivity)
        (by dsimp only [a,b,t,d,e,f,N,dot,Y]; packed_ring)

  · rcases le_total c 0 with h | h
    · left
      let r := -c
      have hr : 0 ≤ r := neg_nonneg.mpr h
      exact cert 12167
        (64 * (7223*r^3 + 9300*r^2*b + 1662*r*b^2 + 13*b^3))
        (by positivity) (by positivity)
        (by dsimp only [r,c,b,t,d,e,f,N,dot,Z]; packed_ring)
    · right
      exact cert 2839714
        (784027*a^5 + 32874625*a^4*c + 309774190*a^3*c^2 +
          1308981410*a^2*c^3 + 2331254375*a*c^4 + 495307373*c^5)
        (by positivity) (by positivity)
        (by dsimp only [c,a,t,d,e,f,N,dot,Y]; packed_ring)
  · exact cert 38950081
      (256 * (1405684*a^4 + 7501264*a^3*b + 27020895*a^2*b^2 +
        22737874*a*b^3 + 5472625*b^4) * t^2)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,polarCoeff1,quarterTurn]; packed_ring)
  · exact cert 6241
      (1658880 * (5*a^2 + 1840*a*b + 773*b^2) * t^4)
      (by positivity) (by positivity)
      (by dsimp only [a,b,t,d,e,f,N,dot,Z,polarCoeff2,quarterTurn]; packed_ring)

def size (P : Point) : ℝ := max (|Z P| ^ 5) (|Y P| ^ 3)

lemma size_low (P : Point) : 10^12 * N P ^ 30 ≤ size P := by
  have hn := N_nonneg P
  rcases (angular P).lower with h|h
  · calc
      _ ≤ (256 * N P ^ 6)^5 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Z P|^5 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_left _ _
  · calc
      _ ≤ (10000 * N P ^ 10)^3 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ |Y P|^3 := pow_le_pow_left₀ (by positivity) (h.trans (neg_le_abs _)) _
      _ ≤ _ := le_max_right _ _

lemma size_high (P : Point) : size P ≤ 10^13 * N P ^ 30 := by
  have hn := N_nonneg P
  refine max_le ?_ ?_
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).z_le 5).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply (pow_le_pow_left₀ (abs_nonneg _) (angular P).y_le 3).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma size_compare {P Q : Point} (h : 0.999 * N P ≤ N Q) :
    size P ≤ 16 * size Q := by
  have hn := N_nonneg P
  calc
    _ ≤ _ := size_high P
    _ ≤ 16 * (10^12 * (0.999 * N P)^30) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 16 * (10^12 * N Q^30) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (size_low Q) (by norm_num)

lemma N_low {P : Point} (h : 1 ≤ size P) : 0.36 ≤ N P := by
  by_contra! h'
  apply (h.trans (size_high P)).not_gt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h'.le 30) (by positivity)) (by norm_num)

set_option exponentiation.threshold 300 in
lemma N_high {P : Point} (h : size P ≤ 2^270) : N P ≤ 204 := by
  by_contra! h'
  apply ((size_low P).trans h).not_gt
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) h'.le 30) (by positivity))

/- Now the estimates in a (nearly) reduced frame. The small tolerance will
simplify minimization. -/

structure ShortPair (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  low : 0.36 ≤ N P
  ordered : 0.999 * N P ≤ N Q
  centered : |dot P Q| ≤ 0.5 * N P

namespace ShortPair

variable {P Q : Point} (h : ShortPair P Q)
include h

lemma pos : 0 < N P := lt_of_lt_of_le (by norm_num) h.low

lemma gram_le : N P * N Q ≤ 1 + (0.5 * N P)^2 := by
  rw [gram, h.det_sq, ← sq_abs (dot P Q)]
  gcongr
  exact h.centered

lemma high : N P ≤ 1.156 := by
  by_contra! hb
  linarith only [
    mul_le_mul_of_nonneg_left h.ordered (N_nonneg P),
    h.gram_le,
    pow_le_pow_left₀ (by norm_num) hb.le 2]

lemma high' : N Q ≤ 3.1 := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [
    mul_le_mul_of_nonneg_left h.high (N_nonneg P),
    h.low, h.gram_le]

lemma boundZ : |Z P| ≤ 768 := by
  apply (angular P).z_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 6) (by positivity)).trans (by norm_num)

lemma boundY : |Y P| ≤ 90000 := by
  apply (angular P).y_le.trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (N_nonneg P) h.high 10) (by positivity)).trans (by norm_num)

lemma boundB : 2 * |polarCoeff1 P Q| ≤ 600 + |Z P| := by
  have idn :
      N P * polarCoeff1 P Q = det P Q * polarCoeff1 P (quarterTurn P) + dot P Q * Z P := by
    dsimp only [N, dot, polarCoeff1, det, quarterTurn, Z]; packed_ring
  have hN := N_nonneg P
  have hdet : |det P Q| = 1 := by
    rcases sq_eq_one_iff.mp h.det_sq with e | e <;> simp [e]
  have absB : |polarCoeff1 P (quarterTurn P)| ≤ 144 * N P ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (angular P).b_le
  have step : N P * |polarCoeff1 P Q| ≤ 144 * N P ^ 6 + 0.5 * N P * |Z P| := by
    rw [← abs_of_nonneg hN, ← abs_mul, idn, abs_of_nonneg hN]
    apply (abs_add_le _ _).trans
    rw [abs_mul, hdet, one_mul, abs_mul]
    exact add_le_add absB (mul_le_mul_of_nonneg_right h.centered (abs_nonneg _))
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [step,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN h.high 5) hN, hN]

lemma boundC : |polarCoeff2 P Q| ≤ |polarCoeff1 P Q| + 2 * |Z P| := by
  have idn : N P ^ 2 * polarCoeff2 P Q =
      det P Q ^ 2 * polarCoeff2 P (quarterTurn P) +
      2 * dot P Q * N P * polarCoeff1 P Q -
      dot P Q ^ 2 * Z P := by
    dsimp only [N, dot, polarCoeff1, polarCoeff2, det, quarterTurn, Z]; packed_ring
  have hN := N_nonneg P
  have hd := h.centered
  have absC : 6 * |polarCoeff2 P (quarterTurn P)| ≤ |Z P| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [mul_pow, sq_abs, sq_abs, ← mul_pow]
    exact (angular P).c_le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  calc
    N P ^ 2 * |polarCoeff2 P Q|
        = |polarCoeff2 P (quarterTurn P) + 2 * dot P Q * N P * polarCoeff1 P Q - dot P Q^2 * Z P| := by
          rw [h.det_sq, one_mul] at idn
          rw [← idn, abs_mul, abs_of_nonneg (sq_nonneg (N P))]
    _ ≤ |polarCoeff2 P (quarterTurn P)| + |2 * dot P Q * N P * polarCoeff1 P Q| +
          |dot P Q^2 * Z P| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |polarCoeff2 P (quarterTurn P)| + 2 * (0.5 * N P) * N P * |polarCoeff1 P Q| +
          (0.5 * N P)^2 * |Z P| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hN, show |(2:ℝ)| = 2 by norm_num]
        gcongr

    _ ≤ N P ^ 2 * (|polarCoeff1 P Q| + 2 * |Z P|) := by
      linarith only [absC, abs_nonneg (Z P),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.low 2)
          (abs_nonneg (Z P))]

lemma size_plus : size Q ≤ 16 * size (add P Q) := by
  have e : N (add P Q) = N P + N Q + 2 * dot P Q := by
    dsimp only [N, dot, add]; packed_ring
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).1, N_nonneg Q]

lemma size_minus : size Q ≤ 16 * size (add (dil (-1) P) Q) := by
  have e : N (add (dil (-1) P) Q) = N P + N Q - 2 * dot P Q := by
    dsimp only [N, dot, add, dil]; packed_ring
  apply size_compare
  linarith only [e, (abs_le.mp h.centered).2, N_nonneg Q]

lemma box {m n : ℝ} (hs : size (add (dil m P) (dil n Q)) ≤ 2^270) :
    |m| < 26 ∧ |n| < 16 := by
  let R := add (dil m P) (dil n Q)
  have hR : N R ≤ 204 := N_high hs
  have hm : det R Q = m * det P Q := by
    dsimp only [R, add, dil, det]; packed_ring
  have hn : det P R = n * det P Q := by
    dsimp only [R, add, dil, det]; packed_ring
  have hm' := (det_sq_le R Q).trans
    (mul_le_mul hR h.high' (N_nonneg Q) (by positivity))
  have hn' := (det_sq_le P R).trans
    (mul_le_mul h.high hR (N_nonneg R) (by positivity))
  rw [hm, mul_pow, h.det_sq, mul_one] at hm'
  rw [hn, mul_pow, h.det_sq, mul_one] at hn'
  exact ⟨abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hm' (by norm_num)) (by positivity)),
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hn' (by norm_num)) (by positivity))⟩

end ShortPair

end
end OAI.NumberTheory.Beal.Edwards
