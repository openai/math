module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Along
import Mathlib.Analysis.Polynomial.Basic

/-!
# Homogeneity

* `tangent p x`: first derivative at x as a linear form.
* `p.Homog k`: homogeneous of degree k. Derivative decreases degree.
* `IsPoly.eq_pow_of_bound`: a scalar polynomial bounded by C times a
  monomial on positive rationals is itself a monomial.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul

namespace Poly

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def tangent (p : Poly E) (x : E) : E →L[ℝ] ℝ where
  toFun v := (d v • p) x
  map_add' v w := by rw [map_add, add_smul, add_apply]
  map_smul' r v := by rw [map_smul, smul_assoc, smul_apply]; rfl
  cont := (p.isPoly_d (fun _ => .const _) IsPoly.lin).continuous

@[simp] lemma tangent_apply (p : Poly E) (x v : E) :
    p.tangent x v = (d v • p) x := rfl

lemma eq_tangent_of_along {p : Poly E} (h : ∀ v, p.Along v) (x : E) :
    p x = p 0 + p.tangent 0 x := by simpa using (h x).eval_add 0

@[expose] def Homog (p : Poly E) (k : ℕ) : Prop :=
  ∀ (r : ℝ) (x : E), p (r • x) = r^k * p x

variable {p q : Poly E} {k l : ℕ}

open Polynomial

lemma homog_iff_line :
    p.Homog k ↔ ∀ x, line 0 x p = X^k * C (p x) := by
  constructor
  · intro h x
    exact Polynomial.funext fun t => by rw [eval_line, zero_add, h t x, eval_mul, eval_pow, eval_X, eval_C]
  · intro h r x
    simpa only [eval_line, zero_add, eval_mul, eval_pow, eval_X, eval_C] using congrArg (eval r) (h x)

lemma homog_of_infinite {s : Set ℝ} (hs : s.Infinite)
    (h : ∀ r ∈ s, ∀ x, p (r • x) = r^k * p x) :
    p.Homog k :=
  homog_iff_line.mpr fun x => Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono
    fun r hr => by rw [Set.mem_ofPred_eq, eval_line, zero_add, h r hr, eval_mul, eval_pow, eval_X, eval_C])

namespace Homog

lemma line_zero (hp : p.Homog k) (x : E) : line 0 x p = X^k * C (p x) :=
  homog_iff_line.mp hp x

lemma const (hp : p.Homog 0) (x : E) : p x = p 0 := by simpa using (hp 0 x).symm

lemma eq_algebraMap (hp : p.Homog 0) : p = algebraMap ℝ _ (p 0) := by
  ext x
  rw [algebraMap_apply]
  exact hp.const x

lemma at_zero (hp : p.Homog k) (hk : k ≠ 0) : p 0 = 0 := by
  simpa [zero_pow hk] using hp 0 0

lemma zero : (0 : Poly E).Homog k := fun _ _ => by simp

lemma add (hp : p.Homog k) (hq : q.Homog k) : (p+q).Homog k :=
  fun r x => by simp [hp r x, hq r x, mul_add]

lemma neg (hp : p.Homog k) : (-p).Homog k :=
  fun r x => by simp [hp r x]

lemma sub (hp : p.Homog k) (hq : q.Homog k) : (p-q).Homog k := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma smul (hp : p.Homog k) (a : ℝ) : (a • p).Homog k :=
  fun r x => by rw [smul_apply, smul_apply, hp r x, mul_left_comm]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Poly E}
    (h : ∀ i ∈ s, (f i).Homog k) : (∑ i ∈ s, f i).Homog k := by
  intro r x
  rw [sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi r x

lemma mul (hp : p.Homog k) (hq : q.Homog l) : (p*q).Homog (k+l) := by
  intro r x
  rw [mul_apply, mul_apply, hp r x, hq r x, pow_add, mul_mul_mul_comm]

lemma comp (hp : p.Homog k) (L : F →L[ℝ] E) : (Poly.comp L p).Homog k :=
  fun _ _ => by rw [comp_apply, map_smul, hp, comp_apply]

lemma lin (L : E →L[ℝ] ℝ) : (Poly.lin L).Homog 1 := fun _ _ => by simp

lemma eq_tangent (hp : p.Homog 1) (x : E) : p x = p.tangent 0 x := by
  rw [tangent_apply, ← coeff_one_line, hp.line_zero, coeff_mul_C]
  simp

lemma eq_lin (hp : p.Homog 1) : p = Poly.lin (p.tangent 0) := by
  ext x
  rw [lin_apply]
  exact hp.eq_tangent x

lemma d_eq_zero (hp : p.Homog 0) (v : E) : d v • p = 0 := by
  rw [hp.eq_algebraMap, d_const]

lemma d (hp : p.Homog (k+1)) (v : E) : (d v • p).Homog k := by
  apply homog_of_infinite (Set.Ioi_infinite (0 : ℝ))
  intro r hr x
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id _ _
  have he : Poly.comp L p = r^(k+1) • p := by
    ext y
    simpa [L] using hp r y
  apply mul_left_cancel₀ (show 0 < r from hr).ne'
  have he' := congrArg (fun q : Poly _ => (Eul.d v • q) x) he
  rw [smul_comp, DiffOp.push_d, comp_apply, smul_comm, smul_apply, show L v = r • v from rfl,
    map_smul, smul_assoc, smul_apply, pow_succ', mul_assoc] at he'
  exact he'

lemma d' (hp : p.Homog k) (v : E) : (Eul.d v • p).Homog (k-1) := by
  cases k with
  | zero => rw [hp.d_eq_zero]; exact .zero
  | succ k => exact hp.d v

lemma d_self (hp : p.Homog k) (x : E) : (Eul.d x • p) x = k * p x := by
  have : (Eul.d x • p) x = (line 0 x (Eul.d x • p)).eval 1 := by simp
  rw [this, ← derivative_line, hp.line_zero, derivative_mul, derivative_X_pow]
  simp

lemma prod_d {ι : Type*} (s : Finset ι) (v : ι → E) (hp : p.Homog k) :
    ((∏ i ∈ s, Eul.d (v i)) • p).Homog (k - s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_smul, Finset.card_insert_of_notMem hi, ← Nat.sub_sub]
    exact ih.d' _

lemma prod_d_zero {ι : Type*} {s : Finset ι} (v : ι → E)
    (hp : p.Homog k) (hlt : k < s.card) :
    (∏ i ∈ s, Eul.d (v i)) • p = 0 := by
  classical
  cases s using Finset.induction_on with
  | empty => simp at hlt
  | @insert i s hi =>
    rw [Finset.prod_insert hi, mul_smul]
    rw [Finset.card_insert_of_notMem hi] at hlt
    have h := hp.prod_d s v
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    exact h.d_eq_zero _

lemma d₂_quadratic (hp : p.Homog 2) (x y : E) :
    (Eul.d x ^ 2 • p) y = 2 * p x := by
  have h : (Eul.d x • p).Homog 1 := hp.d _
  rw [pow_two, mul_smul, (h.d x).const]
  simpa [tangent_apply, hp.d_self] using (h.eq_tangent x).symm

end Homog

lemma d_pow_apply (p : Poly E) (v x : E) (n : ℕ) :
    (d v ^ n • p) x = n.factorial * (line x v p).coeff n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, ih, ← derivative_line, coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

lemma Homog.d_pow (hp : p.Homog k) (x y : E) : (Eul.d x ^ k • p) y = k.factorial * p x := by
  have h : (Eul.d x ^ k • p).Homog 0 := by simpa using hp.prod_d (Finset.range k) (fun _ => x)
  rw [h.const, d_pow_apply, hp.line_zero, coeff_mul_C]
  simp

end Poly

open Filter Topology Polynomial

private lemma bound_aux {P : Polynomial ℝ} {c : ℝ} {k : ℕ}
    (h : ∀ r : ℚ, 0 < r → |P.eval (r : ℝ)| ≤ c * (r : ℝ)^k)
    (x : ℝ) : P.eval x = x^k * P.eval 1 := by
  induction k generalizing P with
  | zero =>
    have hd : P.degree ≤ 0 := by
      by_contra! hd
      obtain ⟨a, ha⟩ := eventually_atTop.1
        ((P.abs_tendsto_atTop hd).eventually (eventually_gt_atTop c))
      obtain ⟨r, hr⟩ := exists_rat_gt (max a 0)
      obtain ⟨hra, hr0⟩ := max_lt_iff.mp hr
      apply not_lt_of_ge _ (ha _ hra.le)
      simpa using h r (by exact_mod_cast hr0)
    rw [eq_C_of_degree_le_zero hd]
    simp
  | succ k ih =>
    have hp : P.coeff 0 = 0 := by
      have hc : IsClosed {r : ℚ | |P.eval (r : ℝ)| ≤ c * (r : ℝ)^(k+1)} :=
        isClosed_le (by simp_rw [eval_eq_sum, Polynomial.sum]; fun_prop) (by fun_prop)
      have := closure_minimal (s := Set.Ioi 0)
        (t := {r : ℚ | |P.eval (r : ℝ)| ≤ c * (r : ℝ)^(k+1)}) (fun r hr => h r hr) hc
        (show (0 : ℚ) ∈ closure (Set.Ioi 0) by simp)
      simpa [coeff_zero_eq_eval_zero] using this
    obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr hp
    rw [eval_mul, eval_X, ih, eval_mul, eval_X, one_mul, pow_succ', mul_assoc]
    intro r hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    apply le_of_mul_le_mul_left _ hr'
    simpa only [eval_mul, eval_X, abs_mul, abs_of_pos hr', pow_succ', mul_left_comm c (r : ℝ)]
      using h r hr

/-- A polynomial bounded by a monomial on positive rationals is a multiple
of that monomial everywhere. -/
lemma IsPoly.eq_pow_of_bound {f : ℝ → ℝ} (hf : IsPoly f) {c : ℝ} {k : ℕ}
    (h : ∀ r : ℚ, 0 < r → |f r| ≤ c * (r : ℝ)^k)
    (x : ℝ) : f x = x^k * f 1 := by
  obtain ⟨p, rfl⟩ := hf
  simpa using bound_aux (P := Poly.line 0 1 p) (c := c) (k := k) (by simpa) x

end OAI.NumberTheory.BSD.RADCOM.Eul
