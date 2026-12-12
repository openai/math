module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields

/-!
# Fixed versus moving places

A cost supported on fixed places and bounded (by a standard number) at
each of them has bounded mean. We need no
restriction to bounded degree. The proof uses saturation to get a
finite subcover from bounds by a countable family of costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable {M K} [M.Basic] [M.NumberFieldTheory K]

namespace Place

variable (v : M.Place K)

lemma limited_logAbs_natCast (n : ℕ) : Limited (M.logAbs (n : M.ty K) v) := by
  have h : |M.logAbs (n : M.ty K) v| ≤ M.height (n : M.ty K) := by
    rw [← M.ofNat_natCast]; exact PrimeLaws.logAbs_ofNat_le v n
  exact (M.limited_height_natCast K n).of_abs_le (h.trans (le_abs_self _))

lemma logAbs_natCast_of_moving (h : v.Moving) (n : ℕ) : M.logAbs (n : M.ty K) v = 0 := by
  simpa using v.logAbs_ofNat_zero n (h n)

lemma not_isInf (h : v.Moving) : ¬ v.IsInf :=
  v.prime_eq_zero_iff.not.mp (show Unlimited v.prime from h).pos.ne'

omit [M.NumberFieldTheory K] in
lemma exists_prime (h : ¬ v.Moving) : ∃ n : ℕ, v.prime = n := by
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact M.exists_natCast_of_le (le_of_not_gt hn)

omit [M.NumberFieldTheory K] in
lemma unlimited_logP (h : v.Moving) : Unlimited v.logP :=
  (show Unlimited v.prime from h).ofNat.log

lemma limited_logP (h : ¬ v.Moving) : Limited v.logP := by
  rw [← neg_neg v.logP, ← v.logAbs_prime]
  obtain ⟨n, hn⟩ := v.exists_prime h
  rw [hn, M.ofNat_natCast]
  exact (v.limited_logAbs_natCast n).neg

lemma limited_step (h : ¬ v.Moving) : Limited v.step :=
  (v.limited_logP h).of_le v.step_nonneg v.step_le_logP

private lemma large_fixed (h : ¬ v.Moving) :
    ∃ n : ℕ, 1 ≤ 2 * |M.logAbs (n : M.ty K) v| := by
  have h2 : 1 ≤ 2 * M.log 2 := by
    have hb := M.log_le_sub_one_of_pos (inv_pos.mpr zero_lt_two)
    rw [M.log_inv] at hb
    linarith only [hb]
  by_cases hv : v.IsInf
  · refine ⟨2, ?_⟩
    have hv' : v.abv 2 = 2 := by simpa using v.abv_ofNat hv ((2 : ℕ) : M.N)
    rw [Nat.cast_ofNat, M.logAbs_apply, hv']
    exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  obtain ⟨n, hn⟩ := v.exists_prime h
  refine ⟨n, ?_⟩
  rw [← M.ofNat_natCast, ← hn, v.logAbs_prime, abs_neg, abs_of_nonneg v.logP_nonneg]
  refine h2.trans (mul_le_mul_of_nonneg_left (M.log_le_log zero_lt_two ?_) zero_le_two)
  simpa using M.ofNat_le.mpr (v.two_le_prime hv)

end Place

variable [M.Saturated]

private lemma bound_mean_of_cover {ι : Type*} [Countable ι]
    (μ : M.Cost K) (a : ι → M.Cost K)
    (ha : ∀ i, 0 ≤ a i) (hL : ∀ i, Limited (M.mean (a i)))
    (cover : ∀ v, ∃ i, μ v ≤ a i v) :
    ∃ n : ℕ, M.mean μ ≤ n := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ v, ∃ i ∈ s, μ v ≤ a i v := by
    by_contra h
    obtain ⟨v, hv⟩ := M.saturate (fun i v => a i v < μ v)
      (fun i => M.internal_cost_lt _ _) (fun s => by
        obtain ⟨v, hv⟩ := not_forall.mp (not_exists.mp h s)
        exact ⟨v, fun i hi => lt_of_not_ge (fun hle => hv ⟨i, hi, hle⟩)⟩)
    obtain ⟨i, hi⟩ := cover v
    exact (hv i).not_ge hi
  have hle : μ ≤ ∑ i ∈ s, a i := Cost.le_iff.mpr fun v => by
    obtain ⟨i, hi, hμ⟩ := hs v
    exact hμ.trans (Cost.le_iff.mp (Finset.single_le_sum (fun j _ => ha j) hi) v)
  obtain ⟨n, hn⟩ : Limited (M.mean (∑ i ∈ s, a i)) := by
    rw [M.mean_sum]
    exact Limited.sum (fun i _ => hL i)
  exact ⟨n, (M.mean_mono hle).trans ((le_abs_self _).trans hn)⟩

/-- Ignore locally bounded errors on fixed places. A cost which is
bounded above at each place and nonpositive at moving places has a
bounded-above mean. -/
theorem fixedCost (μ : M.Cost K) (h : ∀ v, ∃ n : ℕ, μ v ≤ n)
    (hm : ∀ v, v.Moving → μ v ≤ 0) : ∃ n : ℕ, M.mean μ ≤ n := by
  refine bound_mean_of_cover μ (fun i : ℕ × ℕ => i.1 • |M.logAbs (i.2 : M.ty K)|) ?_ ?_ ?_
  · exact fun _ => nsmul_nonneg (abs_nonneg _) _
  · intro i
    rw [M.mean_nsmul, M.mean_abs_logAbs]
    exact (Limited.natCast _).mul ((Limited.ofNat 2).mul (M.limited_height_natCast _ _))
  · intro v
    by_cases hv : v.Moving
    · exact ⟨(0, 0), by simpa using hm v hv⟩
    obtain ⟨n, hn⟩ := h v
    obtain ⟨m, hlog⟩ := v.large_fixed hv
    refine ⟨(n * 2, m), ?_⟩
    rw [Cost.nsmul_apply, Cost.abs_apply, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact hn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
