module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
public import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegralLabels
import OAI.NumberTheory.EffectiveVojta.Jacobian.ClearedDegree
import OAI.NumberTheory.Transcendence.MatrixApprox.Det
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

/-- Log size bound. -/
@[expose] public def Short (r : ℝ) (z : ℤ) : Prop := ‖z‖ ≤ exp r

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Short

variable {a b : ℤ}

public lemma iff_abs : Short r a ↔ |(a : ℝ)| ≤ exp r := by rw [Short, Int.norm_eq_abs]
public alias ⟨abs_le, _⟩ := iff_abs

public lemma mono (ha : Short r a) (h : r ≤ s) : Short s a :=
  le_trans ha (Real.exp_le_exp.mpr h)

public lemma mul (ha : Short r a) (hb : Short s b) : Short (r + s) (a * b) := by
  rw [Short, Real.exp_add, norm_mul]
  exact mul_le_mul ha hb (by positivity) (by positivity)

lemma pow (ha : Short r a) (k : ℕ) : Short (k * r) (a ^ k) := by
  rw [Short, Real.exp_nat_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ha k

public lemma sub (ha : Short r a) (hb : Short r b) : Short (r + 1) (a - b) := by
  refine (norm_sub_le ..).trans ((add_le_add ha hb).trans ?_)
  rw [Real.exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos r).le

public lemma sum {f : I → ℤ} (hf : ∀ i, Short r (f i)) :
    Short (Fintype.card I + r) (∑ i, f i) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by simp))
    (Real.exp_pos r).le

end Short

-- Explicit version of the eval bound computation in norm_aeval_le.
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
private lemma eval_short {p : MvPolynomial I ℤ} (hp : IntMvSize n r p)
    {x : I → ℤ} (hs : 0 ≤ s) (hx : ∀ i, Short s (x i)) :
    Short (Fintype.card I * n + r + n * s) (eval x p) := by
  refine (norm_eval_le_pow (Real.one_le_exp hs) hx p).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, Real.exp_add, ← Nat.card_eq_fintype_card]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp.coeff i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hp.deg) (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hp.deg hs

-- Differentiation increases the log size bound by at most the degree bound.
omit [Fintype I] in
private lemma diff_size {p : MvPolynomial I ℤ} (hp : IntMvSize n r p) (i : I) :
    IntMvSize n (r + n) (pderiv i p) := by
  refine ⟨(Nat.cast_le.mpr (degree_pderiv ..)).trans hp.deg, fun m => ?_⟩
  have hd : coeff m (pderiv i p) = coeff (m + Finsupp.single i 1) p * (m i + 1) :=
    coeff_pderiv p m
  rw [hd]
  by_cases z : coeff (m + Finsupp.single i 1) p = 0
  · rw [z, zero_mul, norm_zero]; positivity
  have u := monomial_le_degreeOf i (mem_support_iff.mpr z)
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at u
  rw [Real.exp_add, norm_mul, ← Nat.cast_add_one, Int.norm_natCast]
  refine mul_le_mul (hp.coeff _) ?_ (by positivity) (by positivity)
  exact (Nat.cast_le.mpr (u.trans (degreeOf_le_totalDegree ..))).trans
    (hp.deg.trans (by linarith only [Real.add_one_le_exp n]))

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

/-- Coarse parameters and size of the polynomials in the frame. -/
public structure Bounds (n r : ℝ) : Prop where
  n0 : 10 ≤ n
  ci : Fintype.card I ≤ n
  ca : Fintype.card A ≤ n
  long : n ^ 10 ≤ C.m
  scale : C.T = C.m ^ 3
  one : 1 ≤ r
  den : IntMvSize n r C.Z
  num : ∀ a i, IntMvSize n r (C.N a i)

variable {C}

namespace Bounds

local notation "M" => (C.m : ℝ)

public lemma mono (h : C.Bounds n r) (hrs : r ≤ s) : C.Bounds n s :=
  { h with
    one := h.one.trans hrs
    den := h.den.mono le_rfl hrs
    num a i := (h.num a i).mono le_rfl hrs }

public lemma n_le (h : C.Bounds n r) : n ≤ M :=
  (le_self_pow₀ (by linarith only [h.n0]) (by decide)).trans h.long

variable (h : C.Bounds n r) {x : I → ℤ}
include h

-- Common coarse bounds for chart evaluations.
private lemma eval_aux {p : MvPolynomial I ℤ} (hp : IntMvSize n r p)
    (hx : ∀ i, Short (M ^ 2 * r) (x i)) :
    Short (M ^ 4 * r) (eval x p) ∧ ∀ i, Short (M ^ 4 * r) (eval x (pderiv i p)) := by
  have hs : 0 ≤ M ^ 2 * r := mul_nonneg (sq_nonneg _) (zero_le_one.trans h.one)
  have le : Fintype.card I * n + (r + n) + n * (M ^ 2 * r) ≤ M ^ 4 * r := by
    scl only [h.n0, h.n_le, h.ci, h.one]
  have hr : r ≤ r + n := by linarith only [h.n0]
  exact ⟨(eval_short (hp.mono le_rfl hr) hs hx).mono le,
    fun i => (eval_short (diff_size hp i) hs hx).mono le⟩

public lemma short_z (hx : ∀ i, Short (M ^ 2 * r) (x i)) :
    Short (M ^ 4 * r) (C.z x) :=
  (h.eval_aux h.den hx).1

public lemma short_num (hx : ∀ i, Short (M ^ 2 * r) (x i)) (a : A) (i : I) :
    Short (M ^ 4 * r) (eval x (C.N a i)) :=
  (h.eval_aux (h.num a i) hx).1

variable [DecidableEq I]

open OAI.NumberTheory.Transcendence.MatrixApprox in
public lemma short_j (hx : ∀ i, Short (M ^ 2 * r) (x i)) (a : A) :
    Short (M ^ 10 * r) (C.j x a) := by
  let d := M ^ 4 * r
  let e := (Fintype.card I : ℝ)
  have b : Short (e * (log e + (d + d + 1))) (C.jac x a) := by
    rw [jac, clearedJacobian, RingHom.map_det]
    apply MatSmall.norm_det_le
    intro i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_sub, map_mul, map_mul]
    obtain ⟨d₁, d₂⟩ := h.eval_aux h.den hx
    obtain ⟨n₁, n₂⟩ := h.eval_aux (h.num a i) hx
    exact (d₁.mul (n₂ j)).sub (n₁.mul (d₂ j))
  have b' : Short (e * (e + (d + d + 1))) (C.jac x a) :=
    b.mono (by
      have he : 0 ≤ e := Nat.cast_nonneg _
      gcongr
      exact Real.log_le_self he)
  refine (b'.pow C.T).mono ?_
  unfold d e
  rw [h.scale]
  scl only [h.n0, h.n_le, h.ci, h.one]

/-- For such a point, all label entries and the z value have log size
at most m²⁰ r. -/
public lemma short_label {u : LabelData I A} (hx : ∀ i, Short (M ^ 2 * r) (u.x i))
    (hw : Short (M ^ 12 * r) u.w)
    (hy : ∀ a i, Short (M ^ 12 * r) (u.y a i))
    (ht : ∀ a, Short (M ^ 12 * r) (u.t a)) :
    Short (M ^ 20 * r) (C.z u.x) ∧ ∀ i, Short (M ^ 20 * r) (C.label u i) := by
  have hm : 1 ≤ M := (by linarith only [h.n0] : 1 ≤ n).trans h.n_le
  have grow {i j : ℕ} (ij : i ≤ j) : M ^ i * r ≤ M ^ j * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm ij) (zero_le_one.trans h.one)
  have hz := h.short_z hx
  have hj := h.short_j hx
  have twist : Short (M ^ 19 * r) (C.twist u.x) := by
    refine (hz.pow _).mono ?_
    rw [denominatorExponent, h.scale]
    scl only [h.n0, h.n_le, h.ci, h.one]
  have retractionFactor : Short (M ^ 19 * r) (C.retractionFactor u) := by
    refine ((hz.pow _).mul (hw.pow _)).mono ?_
    rw [homogenizingExponent, h.scale]
    scl only [h.n0, h.n_le, h.ci, h.one]
  have lin : Short (M ^ 19 * r) (C.linear u) := by
    refine (Short.sum (fun a => (ht a).mul (hj a))).mono ?_
    scl only [h.n0, h.n_le, h.ca, h.one]
  have jac := (hj C.star).mono (grow (j := 19) (by decide))
  have add₃ : M ^ 19 * r + M ^ 19 * r + M ^ 19 * r ≤ M ^ 20 * r := by
    scl only [h.n0, h.n_le, h.one]
  have add₂ : M ^ 19 * r + M ^ 19 * r ≤ M ^ 20 * r :=
    (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (zero_le_one.trans h.one))).trans add₃
  refine ⟨hz.mono (grow (by decide)), ?_⟩
  intro i
  cases i with
  | x i => exact (hx i).mono (grow (by decide))
  | w => exact hw.mono (grow (by decide))
  | y a i => exact (hy a i).mono (grow (by decide))
  | t a => exact (ht a).mono (grow (by decide))
  | r => exact (lin.mul twist).mono add₂
  | d => exact (jac.mul twist).mono add₂
  | b => exact ((lin.mul retractionFactor).mul jac).mono add₃

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
