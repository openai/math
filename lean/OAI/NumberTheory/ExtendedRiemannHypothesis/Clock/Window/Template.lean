module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Span
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Counting

/-!
# The bit identity and correction template

We derive the bit identity using a Pascal recurrence in place of explicit coefficients.
Writing `M` for the idempotent bit matrix, `D` for insertion of a bit slot,
`E` for the polarized exponential and `U` for the inverse fast factor at speed `a`,
set

```
  H(i,j) = [(D^j U) E]_i          f(i,j) = H(i,j) M
```

where `[_]_i` takes the coefficient at `i` bit slots. As `D E = E M`, we have

```
  H(i+1,j) = H(i,j+1) + f(i,j)
  f(i+1,j) = f(i,j+1) + f(i,j).
```

Using the second identity:

* Expand `M = f(0,0)` up to the diagonal `i+j=2k-1`.
* If `j ≥ k`, expand `f(i,j)` going down in `i`, to the axis `i=0`, staying in
  `j ≥ k` and `i+j < 2k`. On this axis `f(0,j) = [U]_j M`.
* Similarly if `i ≥ k` expand to the axis `j=0`. Now

```
  f(i,0) = H(i,0) - [U]_i (1-M)
```

since `H(i,j)(1-M)` is constant on diagonals, by the first recurrence. And
`H(i,0) = [U E]_i` is a slow coefficient.

This expresses `M` using only slow coefficients and the terms `[U]_i`, `[U]_i M` for
`k ≤ i < 2k`. Applying the spanning results gives the desired correction template.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

variable {C : Type u} [Fintype C] [DecidableEq C]

namespace Problem

noncomputable section

variable (q : Problem C)

private def bit : q.Family :=
  fun x => x.T .bit

private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem

private def H (i j : ℕ) : q.Family :=
  fun x => coeff (Multiset.replicate i .bit)
    ((D .bit)^[j] (fast q.t q.a x.T) * expo x.T)

private def f (i j : ℕ) : q.Family := q.H i j * q.bit

private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl

private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl

private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]

private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]

private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]

private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl

private theorem good_slow (i n : ℕ) (hi : q.k ≤ i) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (q.hk.trans_le hi).ne' huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)

private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) := by
  induction i generalizing j with
  | zero => exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))

private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))

private theorem good_f (i j n : ℕ) (h : i + j + n + 1 = 2 * q.k) :
    q.Good (6 * q.k + n) (q.f i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : q.k ≤ i
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))

private theorem good_bit : q.Good (12 * q.k) q.bit := by
  have := q.hk
  apply ((good_f q 0 0 (2 * q.k - 1) (by omega)).mono (n' := 12 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]

private theorem to_template (hcard : q.terms.card ≤ (2 * q.k + 1) ^ (2 * q.B + 4)) :
    HasTemplate.{u, v} q.t q.B q.a q.b q.m q.k := by
  obtain ⟨c, hc, herr⟩ := good_bit.{u, v} q
  refine ⟨q.terms, c, hcard, fun e => (q.mem_terms e).mp, hc, ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h

end

end Problem

/-- Existence of the single-window correction template. The displacement span bound ensures
that sufficiently high coefficients above the window vanish. -/
public theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    HasTemplate t B a b m k := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨terms, hmem, hcard⟩ := exists_term_finset m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm, terms
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
