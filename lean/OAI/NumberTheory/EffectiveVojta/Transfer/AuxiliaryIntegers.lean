module

public import OAI.NumberTheory.EffectiveVojta.Transfer.IntegerJetBound
import all OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts

-- Truncate.shift

/-!
# Integer auxiliaries over the rationals

Some standard estimates we'll transfer, in particular rounding in the value group
at primes.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open OAI.NumberTheory.Transcendence.Arith Real OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

private theorem step_eq (v : FinPlace ℚ) : OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (.fin v) = step v := by
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  change OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v.place = _
  rw [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_fin, he, Nat.cast_one, div_one]
  rfl

/-- Given mass `f` to truncate and integer `N > 0`: choose one integer `r` with prescribed
orders at all primes. At each prime, shifts by powers of `r` in [-N,N] reduce any log
bounded by `f` to size at most `f/N`. The finite log of `r` itself also costs at most
`f/N`, apart from one step. -/
theorem rounding (f : RealWorld.Cost ℚ) (hf : ∀ v, 0 ≤ f v) (N : ℤ) (hN : 0 < N) :
    ∃ r : ℚ, r ≠ 0 ∧ height r ≤ RealWorld.mean f ∧
      ∀ v : Place ℚ, ¬ v.IsInf →
        |logv v r| ≤ f v ∧ |logv v r| ≤ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v + f v / N ∧
        ∀ y, |logv v y| ≤ f v → ∃ n : ℤ, -N ≤ n ∧ n ≤ N ∧
          |logv v y + n * logv v r| ≤ f v / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  let m (v : FinPlace ℚ) := ⌊f (.fin v) / step v⌋
  let k (v : FinPlace ℚ) := ⌈(m v : ℝ) / N⌉
  have hm v : 0 ≤ m v :=
    Int.floor_nonneg.mpr (div_nonneg (hf _) (step_pos v).le)
  have hm' v : m v * step v ≤ f (.fin v) :=
    (le_div_iff₀ (step_pos v)).mp (Int.floor_le _)
  let g (v : Place ℚ) : ℝ :=
    match v with
    | .inf _ => 0
    | .fin w => k w * step w
  have hg v : 0 ≤ g v := by
    cases v with
    | inf => exact le_rfl
    | fin v =>
      have hk : 0 ≤ k v :=
        Int.ceil_nonneg (div_nonneg (by exact_mod_cast hm v) (by positivity))
      exact mul_nonneg (by exact_mod_cast hk) (step_pos v).le
  have hg' v : g v ≤ f v := by
    cases v with
    | inf => exact hf _
    | fin v =>
      have hk : k v ≤ m v :=
        Int.ceil_le.mpr (div_le_self (by exact_mod_cast hm v) hN1)
      exact le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk : (k v : ℝ) ≤ m v) (step_pos v).le) (hm' v)
  have hfl : Light ⇑f := f.hasFiniteSupport
  have hgl : Light g := light_squeeze light_zero hfl hg hg'
  obtain ⟨r, hr, -, hh, he⟩ := exists_prescribed hgl hg (fun v => ⟨_, rfl⟩)
  refine ⟨r, hr, hh.trans (hgl.hasMean.le hfl.hasMean hg'), ?_⟩
  rintro (_ | v) hv
  · exact (hv rfl).elim
  rw [he, abs_neg, abs_of_nonneg (hg (.fin v)), step_eq]
  have hmn : (m v : ℝ) / N * step v ≤ f (.fin v) / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm' v) (by positivity)
  refine ⟨hg' (.fin v), ?_, ?_⟩
  · have hk : (k v : ℝ) ≤ (m v : ℝ) / N + 1 := (Int.ceil_lt_add_one _).le
    refine (mul_le_mul_of_nonneg_right hk (step_pos v).le).trans ?_
    rw [add_mul, one_mul, add_comm]
    gcongr
  · intro y hy
    have hy' : |ord v y| ≤ m v := by
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (step_pos v), Int.cast_abs]
      rwa [logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v)] at hy
    obtain ⟨n, hn⟩ := Menu.Truncate.shift hN hy'
    refine ⟨n, n.property.1, n.property.2, ?_⟩
    change |logv _ y + n.val * -(k v * step v)| ≤ _
    rw [logv_fin, mul_neg, ← mul_assoc, ← neg_add, abs_neg, ← add_mul,
      abs_mul, abs_of_pos (step_pos v)]
    push_cast at hn
    exact (mul_le_mul_of_nonneg_right hn (step_pos v).le).trans hmn

/-- Noise at all scales by powers of two. -/
theorem grid :
    ∃ v : Place ℚ, ¬ v.IsInf ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ r : ℚ, Whole r ∧ r ≠ 0 ∧ height r ≤ L ∧ |L + logv v r| ≤ 1 := by
  classical
  obtain ⟨⟨v, hv⟩⟩ := (inferInstance : Nonempty (PPlace ℚ 2))
  have hlog : logv (.fin v) 2 = -log 2 := by
    simpa [hv, step] using logv_prime v v
  have hh : height (2 : ℚ) = log 2 := by
    have := height_intCast ℚ 2
    rw [Int.norm_eq_abs] at this
    norm_num at this
    exact this
  have hpos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨.fin v, Place.not_isInf_fin _, fun L hL => ?_⟩
  let n := ⌊L / log 2⌋₊
  have hn : (n : ℝ) * log 2 ≤ L :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hL hpos.le))
  refine ⟨2 ^ n, ⟨2 ^ n, by simp⟩, by positivity, ?_, ?_⟩
  · rwa [height_pow, hh]
  · rw [logv, map_pow, Real.log_pow, ← logv, hlog, mul_neg, ← sub_eq_add_neg,
      abs_of_nonneg (sub_nonneg.mpr hn)]
    have hlt : L < ((n : ℝ) + 1) * log 2 :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
