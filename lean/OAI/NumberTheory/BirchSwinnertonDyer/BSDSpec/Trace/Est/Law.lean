module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Real.Sqrt

/-!
# Dual weights

Let E be expectation on [1,2]. For a response at k, we want a continuous
weight u with 2-norm controlled and the k-th moment against u large compared
to other moments. In the real case only moments of the same parity matter.

Use weight 1, then a centered linear weight giving a response comparable
to standard deviation at a higher degree. For the real case degree 3 we want
the first moment to vanish: take a row operation, i.e. subtract a suitable
constant from the linear weight; we handle this by working directly with
a tilted center.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open Real Set

abbrev Expectation := C(ℝ, ℝ) →ₗ[ℝ] ℝ

/-- Expectation supported on [1,2]. -/
structure Law (E : Expectation) : Prop where
  one : E 1 = 1
  mono {f g} : (∀ x ∈ Icc 1 2, f x ≤ g x) → E f ≤ E g

namespace Law

def X : C(ℝ, ℝ) := ContinuousMap.id ℝ
@[simp] lemma X_apply (x : ℝ) : X x = x := rfl

def dev (z : ℝ) : C(ℝ, ℝ) := X - z • 1
@[simp] lemma dev_apply (z x : ℝ) : dev z x = x-z := by simp [dev]

def var (E : Expectation) : ℝ := E (dev (E X) ^ 2)

/-- A weight whose moments (of relevant parity) charge δ at the
designated slot, are always O(δ), and vanish below. -/
structure Charges (E : Expectation) (real : Prop) (k : ℕ) (δ : ℝ)
    (u : C(ℝ, ℝ)) : Prop where
  norm : E (u ^ 2) ≤ 2
  high : δ ≤ E (X ^ k * u)
  upper (j : ℕ) : (real → j%2 = k%2) → |E (X ^ j * u)| ≤ 2 * 4 ^ j * δ
  below (j : ℕ) : (real → j%2 = k%2) → j < k → E (X ^ j * u) = 0

variable {E : Expectation} (L : Law E)
include L

lemma lower (j : ℕ) : 1 ≤ E (X ^ j) := by
  rw [← L.one]
  exact L.mono (fun x hx => by simpa using one_le_pow₀ (n := j) hx.1)

lemma upper (j : ℕ) : E (X ^ j) ≤ 2 ^ j := by
  calc
    _ ≤ E ((2 ^ j : ℝ) • 1) := by
      apply L.mono
      intro x hx
      simpa using pow_le_pow_left₀ (by linarith [hx.1]) hx.2 j
    _ = _ := by rw [map_smul, L.one, smul_eq_mul, mul_one]

lemma plain {real : Prop} {k : ℕ} (hk : k = 0 ∨ real ∧ k = 1) :
    Charges E real k 1 1 := by
  constructor
  · norm_num [L.one]
  · rw [mul_one]; exact L.lower k
  · intro j _
    rw [mul_one, mul_one, abs_of_pos (by linarith [L.lower j])]
    exact (L.upper j).trans <|
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _).trans (by
        linarith [show (0:ℝ) ≤ 4^j by positivity])
  · intro j he hj
    rcases hk with hk|⟨hr,hk⟩
    · omega
    have := he hr; omega

/-- Center after tilting by X^r. -/
def centerTilt (E : Expectation) (r : ℕ) : ℝ :=
  E (X ^ (r+1)) / E (X ^ r)

lemma center_mem (r : ℕ) : centerTilt E r ∈ Icc 1 2 := by
  have hp := zero_lt_one.trans_le (L.lower r)
  rw [centerTilt, mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · rw [one_mul]
    apply L.mono
    intro x hx
    simp
    exact pow_le_pow_right₀ hx.1 (by omega)
  · rw [← smul_eq_mul, ← map_smul]
    apply L.mono
    intro x hx
    simpa [pow_succ'] using
      mul_le_mul_of_nonneg_right hx.2 (pow_nonneg (by linarith [hx.1] : 0 ≤ x) r)

lemma null (r : ℕ) : E (X ^ r * dev (centerTilt E r)) = 0 := by
  rw [dev, mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
    centerTilt, div_mul_cancel₀ _ (by linarith [L.lower r]), pow_succ, sub_self]

lemma minimizes (r : ℕ) (z : ℝ) :
    E (X ^ r * dev (centerTilt E r) ^ 2) ≤ E (X ^ r * dev z ^ 2) := by
  set y := centerTilt E r
  have exp : X ^ r * dev z ^ 2 = X ^ r * dev y ^ 2 +
      (2 * (y-z)) • (X ^ r * dev y) + (y-z)^2 • (X ^ r) := by
    ext; simp; ring
  rw [exp, map_add, map_add, map_smul, map_smul, L.null, smul_zero, add_zero, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith [L.lower r]))

lemma sq_cmp (r : ℕ) (z : ℝ) :
    E (dev z ^ 2) ≤ E (X ^ r * dev z ^ 2) := by
  refine L.mono fun x hx => ?_
  simp
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx.1)

lemma sq_cmp_upper (j : ℕ) (z : ℝ) : E (X ^ j * dev z ^ 2) ≤ 2 ^ j * E (dev z ^ 2) := by
  rw [← smul_eq_mul ((2:ℝ)^j), ← map_smul]
  refine L.mono fun x hx => ?_
  simp
  gcongr
  · linarith [hx.1]
  · exact hx.2

lemma sq_low (j : ℕ) (z : ℝ) : var E ≤ E (X ^ j * dev z ^ 2) := by
  apply le_trans _ (L.sq_cmp _ _)
  simpa [var, centerTilt, L.one] using (L.minimizes 0 z)

lemma var_nonneg : 0 ≤ var E := by
  rw [← map_zero E]
  exact L.mono fun _ _ => by simp; positivity

lemma sq_high {r : ℕ} (hr : r ≤ 1) :
    E (dev (centerTilt E r) ^ 2) ≤ 2 * var E := by
  have : (2:ℝ)^r ≤ 2 := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
  refine (L.sq_cmp r _).trans ((L.minimizes r (E X)).trans ((L.sq_cmp_upper r _).trans ?_))
  exact mul_le_mul_of_nonneg_right this L.var_nonneg

lemma signal {r j : ℕ} (hr : r ≤ 1) (hj : r ≤ j) :
    0 ≤ E (X ^ j * dev (centerTilt E r)) ∧
    (r < j → var E ≤ E (X ^ j * dev (centerTilt E r))) ∧
    E (X ^ j * dev (centerTilt E r)) ≤ 2 * 4 ^ j * var E := by
  induction j, hj using Nat.le_induction with
  | base =>
    have := L.var_nonneg
    rw [L.null]
    exact ⟨le_rfl, by omega, by positivity⟩
  | succ j _ ih =>
    let z := centerTilt E r
    have step : X ^ (j+1) * dev z =
        z • (X ^ j * dev z) + X ^ j * dev z ^ 2 := by
      ext; simp; ring
    obtain ⟨hz, hz'⟩ : z ∈ Icc 1 2 := L.center_mem r
    rw [step, map_add, map_smul, smul_eq_mul]
    have lo : var E ≤ z * E (X ^ j * dev z) + E (X ^ j * dev z ^ 2) :=
      le_add_of_nonneg_of_le (mul_nonneg (by linarith) ih.1) (L.sq_low _ _)
    refine ⟨L.var_nonneg.trans lo, fun _ => lo, ?_⟩
    calc
      _ ≤ 2 * (2 * 4 ^ j * var E) + 4 ^ j * (2 * var E) := by
        refine add_le_add (mul_le_mul hz' ih.2.2 ih.1 (by norm_num)) ?_
        exact (L.sq_cmp_upper j _).trans <|
          mul_le_mul_of_nonneg (by gcongr; norm_num) (L.sq_high hr)
            (by positivity) (mul_nonneg (by norm_num) L.var_nonneg)
      _ ≤ _ := by
        rw [pow_succ]
        linarith [mul_nonneg (show (0:ℝ) ≤ 4 ^ j by positivity) L.var_nonneg]

lemma second {δ : ℝ} (vp : 0 < δ) (v : var E = δ ^ 2)
    {real : Prop} {k : ℕ} (hk : k = 1 ∨ real ∧ (k = 2 ∨ k = 3)) :
    ∃ u, Charges E real k δ u := by
  -- r is the only relevant lower index.
  let r := k - 2
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := hk.imp_right And.right
  have hr : r ≤ 1 := by omega
  have hrk : r < k := by omega
  have uniq {j : ℕ} (he : real → j%2 = k%2) (hj : j < k) : j = r := by
    rcases hk with h|⟨h,_⟩
    · omega
    have := he h
    omega
  let z := centerTilt E r
  refine ⟨δ⁻¹ • dev z, ?_, ?_, ?_, ?_⟩
  · have sq : (δ⁻¹ • dev z)^2 = (δ^2)⁻¹ • (dev z)^2 := by ext; simp [mul_pow]
    rw [sq, map_smul, smul_eq_mul, inv_mul_le_iff₀ (by positivity), mul_comm, ← v]
    exact L.sq_high hr
  · rw [mul_smul_comm, map_smul, smul_eq_mul, le_inv_mul_iff₀ vp, ← sq, ← v]
    exact (L.signal hr hrk.le).2.1 hrk
  · intro j he
    have hrj : r ≤ j := by
      by_cases hj : j < k
      · exact (uniq he hj).ge
      exact hrk.le.trans (not_lt.mp hj)
    obtain ⟨p,_,h⟩ := L.signal hr hrj
    rw [mul_smul_comm, map_smul, smul_eq_mul,
      abs_of_nonneg (mul_nonneg (by positivity) p), inv_mul_le_iff₀ vp]
    simpa only [show δ * (2 * 4 ^ j * δ) = 2 * 4 ^ j * var E by rw [v]; ring] using h
  · intro j he hj
    rw [mul_smul_comm, map_smul, uniq he hj, L.null, smul_zero]

end Law

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est
