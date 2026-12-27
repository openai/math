module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq

/-!
# Probing the prime sums

Intermediate seam between the arithmetic and analytic sides. A test has to
be well-controlled (`Ready`); measure its jets. We'd like a test with big jet
at a desired slot; seek these for one or several slots (`Hits`). The
arithmetic obstruction says this isn't possible past a certain total cost
(`Budget`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

/-!
## Logarithmic Taylor expansion

Approximate ψ(t-log(1+x)) by its Taylor polynomial in x. Express its coefficients by
the triangular array `stirling`. For the error bound, a useful trick is to hold the
target point fixed while varying the expansion point: the derivative telescopes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Real Finset

def stirling : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k+1, j =>
      -(k * stirling k j + (if j = 0 then 0 else stirling k (j-1))) / (k+1 : ℝ)

lemma stirling_zero {k j : ℕ} (h : k < j) : stirling k j = 0 := by
  induction k generalizing j with
  | zero => rw [stirling, _root_.ite_eq_right (by omega)]
  | succ k ih =>
    rw [stirling, _root_.ite_eq_right (by omega), ih (show k < j by omega), ih (by omega)]
    simp

lemma stirling_ne (k : ℕ) : stirling k k ≠ 0 := by
  induction k with
  | zero => simp [stirling]
  | succ k ih =>
    rw [stirling, _root_.ite_eq_right (by omega), Nat.add_sub_cancel, stirling_zero (by omega),
      mul_zero, zero_add]
    exact div_ne_zero (neg_ne_zero.mpr ih) (by positivity)

def logCoeff (k : ℕ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ range (k+1), stirling k j * iteratedDeriv j ψ y

lemma logCoeff_zero (ψ : ℝ → ℂ) (y : ℝ) : logCoeff 0 ψ y = ψ y := by
  simp [logCoeff, stirling]

variable {ψ : ℝ → ℂ}

lemma hasDerivAt_logCoeff (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) (y : ℝ) :
    HasDerivAt (logCoeff k ψ)
      (-(k+1 : ℂ) * logCoeff (k+1) ψ y - k * logCoeff k ψ y) y := by
  let S j := (stirling k j : ℂ)
  let D j := iteratedDeriv j ψ y
  let prev j := if j = 0 then 0 else stirling k (j-1)
  have sum_prev :
      ∑ j ∈ range (k+2), (prev j : ℂ) * D j = ∑ j ∈ range (k+1), S j * D (j+1) := by
    rw [sum_range_succ']
    simp [prev, S]
  have pad :
      ∑ j ∈ range (k+2), S j * D j = logCoeff k ψ y := by
    rw [sum_range_succ, show S (k+1) = 0 by simp [S, stirling_zero], zero_mul, add_zero]
    rfl
  have recu : -(k+1 : ℂ) * logCoeff (k+1) ψ y =
      k * logCoeff k ψ y + ∑ j ∈ range (k+2), (prev j : ℂ) * D j := by
    rw [← pad, logCoeff, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [stirling]
    change -(k+1 : ℂ) * (↑(-(k * stirling k j + prev j) / (k+1 : ℝ)) * D j) = _
    unfold S
    push_cast
    field_simp
  rw [recu, sum_prev, add_sub_cancel_left]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
  rw [show D (j+1) = _ from congrFun iteratedDeriv_succ y]
  exact (hψ.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (_root_.ENat.natCast_lt_top _)) _).hasDerivAt

def logPoly (u : ℕ) (ψ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑ k ∈ range u, logCoeff k ψ t * (x : ℂ) ^ k

lemma logPoly_zero {u : ℕ} (hu : 0 < u) (y : ℝ) :
    logPoly u ψ y 0 = ψ y := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp [logPoly, sum_range_succ', logCoeff_zero]

lemma hasDerivAt_logPoly {r : ℝ} (hr : 1 + r ≠ 0) (hψ : ContDiff ℝ ∞ ψ) (u : ℕ) (y : ℝ) :
    HasDerivAt (fun s => logPoly u ψ (y + log (1 + s)) s)
      (-(u : ℂ) * logCoeff u ψ (y + log (1+r)) * (r : ℂ) ^ (u-1) / (1+r)) r := by
  have ha := (((hasDerivAt_id' r).const_add 1).log hr).const_add y
  induction u with
  | zero => simpa [logPoly] using (hasDerivAt_const r (0 : ℂ))
  | succ k ih =>
    have hb := (hasDerivAt_logCoeff hψ k _).scomp r ha
    have ht := hb.mul ((hasDerivAt_id' r).ofReal_comp.pow k)
    unfold logPoly
    simp_rw [sum_range_succ]
    convert! ih.add ht using 1
    have : (1:ℂ) + r ≠ 0 := by exact_mod_cast hr
    simp only [Function.comp_apply, Complex.real_smul, Pi.pow_apply]
    cases k <;> simp only [Nat.add_sub_cancel] <;> push_cast <;> field_simp <;> ring

lemma logRemainder {u : ℕ} (hu : 0 < u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ψ : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ∀ {C : ℝ},
    (∀ j ≤ u, ∀ y, ‖iteratedDeriv j ψ y‖ ≤ C) →
    ∀ {x : ℝ}, |x| ≤ 1/2 → ∀ t,
      ‖ψ (t-log (1+x)) - logPoly u ψ t x‖ ≤ B * C * |x| ^ u := by
  let A := ∑ j ∈ range (u+1), |stirling u j|
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * u * A, by positivity, ?_⟩
  intro ψ hψ C hC x hx t
  have hC0 := (norm_nonneg _).trans (hC u le_rfl t)
  have bound (y : ℝ) : ‖logCoeff u ψ y‖ ≤ A * C := by
    unfold A
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hC j (Nat.lt_succ_iff.mp (mem_range.mp hj)) y
  let y := t - log (1+x)
  let f (s : ℝ) := logPoly u ψ (y + log (1+s)) s
  let f' (r : ℝ) : ℂ :=
    -(u : ℂ) * logCoeff u ψ (y + log (1+r)) * (r : ℂ) ^ (u-1) / (1+r)
  let I := Set.Icc (-|x|) |x|
  have low {r} (hr : r ∈ I) : (1:ℝ)/2 ≤ 1+r := by linarith [hr.1]
  have D (r) (hr : r ∈ I) : HasDerivWithinAt f (f' r) I r :=
    (hasDerivAt_logPoly (ne_of_gt <| lt_of_lt_of_le (by norm_num) (low hr)) hψ u y).hasDerivWithinAt
  have B (r) (hr : r ∈ I) : ‖f' r‖ ≤ 2 * u * A * C * |x| ^ (u-1) := by
    have lo : (1:ℝ)/2 ≤ ‖(1:ℂ)+r‖ := (low hr).trans (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _)
    unfold f'
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_neg,
      Complex.norm_natCast]
    calc
      _ ≤ (u : ℝ) * (A*C) * |x| ^ (u-1) / (1/2) := by
        gcongr ?_ * ?_ * ?_ ^ _ / ?_
        · exact bound _
        · exact abs_le.mpr hr
      _ = _ := by ring
  have m := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le D B
    (show x ∈ I from abs_le.mp le_rfl)
    (show 0 ∈ I from abs_le.mp (by simp))
  rw [zero_sub, norm_neg, Real.norm_eq_abs, mul_assoc, ← pow_succ, Nat.sub_add_cancel hu] at m
  simpa [f, logPoly_zero hu, y] using m

end BSDSpec.Trace.Est

/-!
## Completing a few pivot rows to a basis
-/

namespace BSDSpec.Trace.Est

open Finset

/-- Tolerance in the active pivot block. -/
def tolerance (u : ℕ) : ℝ := 1 / (2 * (u+1 : ℝ))

lemma tolerance_pos (u : ℕ) : 0 < tolerance u := by unfold tolerance; positivity

variable {u : ℕ}

/-- Start with a few rows, and leave the rest identity rows. If entries have norm
at most one and the active pivot block is sufficiently close to identity, we
get an invertible matrix, with bounded inverse. -/
lemma pivot (P : Matrix (Fin u) (Fin u) ℂ) (act : Fin u → Prop)
    (row : ∀ i, ¬ act i → ∀ j, P i j = if i = j then 1 else 0)
    (norm_le : ∀ i j, ‖P i j‖ ≤ 1)
    (diag : ∀ i, P i i = 1)
    (small : ∀ i j, act i → act j → i ≠ j → ‖P i j‖ ≤ tolerance u) :
    ∃ Q, P * Q = 1 ∧ Q * P = 1 ∧ ∀ i j, ‖Q i j‖ ≤ 2 * (u+1 : ℝ) := by
  have tol := tolerance_pos u
  have est (x : Fin u → ℂ) : ‖x‖ ≤ 2 * (u+1 : ℝ) * ‖P.mulVec x‖ := by
    let y := P.mulVec x
    have off (j) (hj : ¬ act j) : x j = y j := by
      simp [y, Matrix.mulVec, dotProduct, row _ hj]
    have almost : ‖x-y‖ ≤ u * (tolerance u * ‖x‖ + ‖y‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      by_cases hi : ¬ act i
      · rw [Pi.sub_apply, off i hi, sub_self, norm_zero]
        positivity
      have hi : act i := not_not.mp hi
      rw [show x-y = (1-P).mulVec x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [show u * (tolerance u * ‖x‖ + ‖y‖) =
        ∑ _j : Fin u, (tolerance u * ‖x‖ + ‖y‖) by simp [mul_add]]
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · rw [_root_.ite_eq_left hij, hij, diag, sub_self, zero_mul, norm_zero]
        positivity
      rw [_root_.ite_eq_right hij, zero_sub, norm_mul, norm_neg]
      by_cases hj : act j
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        exact mul_le_mul (small i j hi hj hij) (norm_le_pi_norm x j) (norm_nonneg _) tol.le
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [off j hj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le _ _)).trans (norm_le_pi_norm y j)
    have t : u * tolerance u ≤ 1/(2:ℝ) := by
      unfold tolerance; field_simp; linarith
    change ‖x‖ ≤ 2 * (u+1 : ℝ) * ‖y‖
    linarith [mul_le_mul_of_nonneg_right t (norm_nonneg x), norm_le_norm_sub_add x y]
  have inj : Function.Injective P.mulVec := by
    change Function.Injective P.toLin'
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    simpa [hx] using est x
  obtain ⟨Q,h1,h2⟩ := isUnit_iff_exists.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  refine ⟨Q,h1,h2, fun i j => ?_⟩
  let x := Q.col j
  refine (norm_le_pi_norm x i).trans ((est _).trans ?_)
  apply mul_le_of_le_one_right (by positivity)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  change ‖(P*Q) k j‖ ≤ _
  rw [h1, Matrix.one_apply]
  split <;> simp

open scoped ComplexConjugate

lemma pivot_real {P Q : Matrix (Fin u) (Fin u) ℂ}
    (h1 : P * Q = 1) (h2 : Q * P = 1)
    (hp : ∀ i j, (P i j).im = 0) (i j) : (Q i j).im = 0 := by
  have p : P.map conj = P := Matrix.ext fun i j => Complex.conj_eq_iff_im.mpr (hp i j)
  have q : Q.map conj = Q := by
    refine left_inv_eq_right_inv ?_ h1
    calc
      _ = Q.map conj * P.map conj := by rw [p]
      _ = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Complex.conj_eq_iff_im.mp (show (Q.map conj) i j = _ by rw [q])

end BSDSpec.Trace.Est

/-! ## Probes -/

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

def tilt (c : ℕ → ℂ) (X : ℝ) (ψ : ℝ → ℂ) (j : ℕ) : ℂ :=
  test c X (iteratedDeriv j ψ)

def jet (c : ℕ → ℂ) (X a : ℝ) (ψ : ℝ → ℂ) (i : ℕ) : ℂ :=
  ((X ^ (-a) : ℝ) : ℂ) ^ i *
    ∑ j ∈ Finset.range (i+1), stirling i j * tilt c X ψ j

lemma jet_zero (c : ℕ → ℂ) (X a : ℝ) (ψ : ℝ → ℂ) :
    jet c X a ψ 0 = test c X ψ := by
  simp [jet, stirling, tilt]

/-- Test functions at scale Y. -/
structure Ready (real : Prop) (u : ℕ) (C Y : ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  supp : Function.support ψ ⊆ Set.Icc (-C) C
  im : real → ∀ t, (ψ t).im = 0
  ltwo : l2 ψ ≤ C
  sup : ∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ C * Y ^ (j + 1/2 : ℝ)

variable {u : ℕ}

/-- Scale X^(−a) for shifts, X^b for test functions. Each active jet must be
large; we also ask pivot conditions. -/
def Hits (c : ℕ → ℂ) (real : Prop) (X a b : ℝ) (w s : Fin u → ℝ) (C : ℝ) : Prop :=
  ∀ i, 0 < w i → ∃ ψ, Ready real u C (X ^ b) ψ ∧
    X ^ s i ≤ ‖jet c X a ψ i.val‖ ∧
    (∀ j : Fin u, ‖jet c X a ψ j.val‖ ≤ ‖jet c X a ψ i.val‖) ∧
    (∀ j, 0 < w j → i ≠ j → ‖jet c X a ψ j.val‖ ≤ tolerance u * ‖jet c X a ψ i.val‖)

/-- Range of the arithmetic obstruction. -/
structure Budget (α Z d a b : ℝ) (w s : Fin u → ℝ) : Prop where
  many : 0 < u
  bpos : 0 < b
  gap : b < a
  below : a < 1
  depth : 4 < u * (a-b)
  za : Z * a < 1
  nonneg : ∀ i, 0 ≤ w i
  cap : ∀ i, d * w i < 1
  total : Z * a < ∑ i, d * w i
  target : ∀ i, 0 < w i → α - 1/2 + a/2 + w i < s i

lemma Budget.apos {α Z d a b : ℝ} {w s : Fin u → ℝ} (h : Budget α Z d a b w s) :
    0 < a := h.bpos.trans h.gap

lemma Ready.mono {real : Prop} {C C' Y Y' : ℝ} {ψ : ℝ → ℂ} (h : Ready real u C Y ψ)
    (hC : 0 ≤ C) (hC' : C ≤ C') (hY : 0 ≤ Y) (hY' : Y ≤ Y') :
    Ready real u C' Y' ψ :=
  ⟨h.smooth, h.supp.trans (Set.Icc_subset_Icc (neg_le_neg hC') hC'), h.im, h.ltwo.trans hC',
    fun j hj t => (h.sup j hj t).trans (by gcongr; exact hC.trans hC')⟩

lemma exists_depth {d : ℝ} (hd : 0 < d) (n : ℕ) : ∃ u : ℕ, n < u ∧ 4 < u * d := by
  obtain ⟨u, hu⟩ := exists_nat_gt (max (n:ℝ) (4/d))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hu
  exact ⟨u, by exact_mod_cast h1, (div_lt_iff₀ hd).mp h2⟩

/-- What we need to start the band argument. -/
structure Data where
  c : ℕ → ℂ
  α : ℝ
  Z : ℝ
  d : ℝ
  real : Prop
  α_nonneg : 0 ≤ α
  Z_nonneg : 0 ≤ Z
  d_one : real → d = 1
  d_two : ¬real → d = 2
  im : real → ∀ n, (c n).im = 0
  growth : Growth c α
  mild : Mild c α
  noHits {u : ℕ} {a b C : ℝ} {w s : Fin u → ℝ} :
    Budget α Z d a b w s → 0 < C → ∀ᶠ X in atTop, ¬ Hits c real X a b w s C

lemma Data.d_pos (D : Data) : 0 < D.d := by
  by_cases h : D.real
  · rw [D.d_one h]; norm_num
  · rw [D.d_two h]; norm_num

end BSDSpec.Trace.Est

end OAI.NumberTheory.BirchSwinnertonDyer
