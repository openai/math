module

public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open scoped Topology

variable {ι : Type*}

theorem clm_finite_pi (f : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, f x = ∑ i ∈ s, a i * x i := by
  classical
  have hn := f.continuous.continuousAt (x := 0)
  have hp : f ⁻¹' Set.Iio 1 ∈ 𝓝 0 := hn (Iio_mem_nhds (by simp))
  rw [nhds_pi] at hp
  obtain ⟨s, t, ht, hs⟩ := Filter.mem_pi'.mp hp
  have h0 (x : ι → ℝ) (hx : ∀ i ∈ s, x i = 0) : f x = 0 := by
    by_contra h
    have : f ((f x)⁻¹ • x) < 1 := hs <| by
      intro i hi
      rw [Pi.smul_apply, hx i hi, smul_zero]
      exact mem_of_mem_nhds (ht i)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h] at this
    exact (lt_irrefl _ this)
  refine ⟨s, (fun i => f (Pi.single i 1)), fun x => ?_⟩
  have := h0 (x - ∑ i ∈ s, x i • (Pi.single i 1 : ι → ℝ)) (by
    intro j hj
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem _ hj]
    · simp
    · intro i _ h
      simp [Ne.symm h])
  rw [map_sub, map_sum, sub_eq_zero] at this
  simpa [mul_comm] using this

/-- Binary observations of a cone suffice if coordinates are nonnegative
and include zero and sums. -/
theorem mem_closure_of_order {K : Set (ι → ℝ)} {x : ι → ℝ}
    (hc : Convex ℝ K) (hz : (0 : ι → ℝ) ∈ K)
    (hp : ∀ ⦃y⦄, y ∈ K → 0 ≤ y)
    (hd : ∀ ⦃y⦄, y ∈ K → ∀ r : ℝ, 0 ≤ r → r • y ∈ K)
    (h0 : ∃ i, ∀ y ∈ insert x K, y i = 0)
    (hadd : ∀ i j, ∃ k, ∀ y ∈ insert x K, y k = y i + y j)
    (ho : ∀ i j, (∀ y ∈ K, y i ≤ y j) → x i ≤ x j) :
    x ∈ closure K := by
  classical
  have hx : x ∈ insert x K := Set.mem_insert ..
  obtain ⟨i₀, hi₀⟩ := h0
  have hpx (i) : 0 ≤ x i := by
    rw [← hi₀ x hx]
    refine ho _ _ fun y hy => ?_
    rw [hi₀ y (Set.mem_insert_of_mem _ hy)]
    exact hp hy i
  have hmul (i : ι) (n : ℕ) : ∃ k, ∀ y ∈ insert x K, y k = n * y i := by
    induction n with
    | zero => exact ⟨i₀, fun y hy => by simp [hi₀ _ hy]⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := hadd k i
      exact ⟨l, fun y hy => by rw [hl y hy, hk y hy]; push_cast; ring⟩
  by_contra H
  obtain ⟨f, b, hb, hf⟩ := geometric_hahn_banach_point_closed hc.closure isClosed_closure H
  obtain ⟨s, a, ha⟩ := clm_finite_pi f
  have hb' : f x < 0 := hb.trans (by simpa using hf 0 (subset_closure hz))
  have hf' (y) (hy : y ∈ K) : 0 ≤ f y := by
    by_contra! g
    have := hf _ (subset_closure (hd hy (f x / f y) (div_pos_of_neg_of_neg hb' g).le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ g.ne] at this
    exact hb.asymm this
  obtain ⟨r, hr⟩ := exists_nat_gt ((∑ i ∈ s, x i) / (-f x))
  rw [div_lt_iff₀ (by linarith)] at hr
  -- Round r*a upward to integers. Represent the resulting sum as a difference.
  let w i := ⌈(r : ℝ) * a i⌉
  have hw (t : Finset ι) : ∃ i j, ∀ y ∈ insert x K,
      y j - y i = ∑ k ∈ t, w k * y k := by
    induction t using Finset.induction_on with
    | empty => exact ⟨i₀, i₀, by simp⟩
    | @insert k t h ih =>
      obtain ⟨i,j,hij⟩ := ih
      obtain ⟨m, n, hk⟩ : ∃ m n : ℕ, w k = n - (m : ℤ) :=
        ⟨(-w k).toNat, (w k).toNat, by omega⟩
      obtain ⟨i',hi'⟩ := hmul k m
      obtain ⟨j',hj'⟩ := hmul k n
      obtain ⟨i'',hi''⟩ := hadd i i'
      obtain ⟨j'',hj''⟩ := hadd j j'
      refine ⟨i'', j'', fun y hy => ?_⟩
      rw [hi'' y hy, hj'' y hy, hi' y hy, hj' y hy,
        Finset.sum_insert h, hk, ← hij y hy]
      push_cast
      ring
  obtain ⟨i,j,hij⟩ := hw s
  have hg : x i ≤ x j := by
    refine ho _ _ fun y hy => ?_
    rw [← sub_nonneg, hij y (Set.mem_insert_of_mem _ hy)]
    refine (mul_nonneg (Nat.cast_nonneg r) (hf' y hy)).trans ?_
    rw [ha, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (hp hy k)
  have : x j - x i ≤ r * f x + ∑ k ∈ s, x k := by
    rw [hij x hx, ha, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (hpx k)
  linarith only [this, hg, hr]

end OAI.Analysis.Langlands
