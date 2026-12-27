module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift

/-!
# Toric covers and finite dissection of Laurent expansions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Rift

/-! ### Pull back along X ↦ Xⁿ -/

section
variable {n : ℕ} (hn : 0 < n)

private def widen : ℤ ↪o ℤ :=
  have h : StrictMono (fun i : ℤ => n * i) :=
    fun _ _ hij => mul_lt_mul_of_pos_left hij (by exact_mod_cast hn)
  ⟨⟨_, h.injective⟩, h.le_iff_le⟩

private lemma pullable (x : Rift p) :
    ∃ y, laur y = HahnSeries.embDomain (widen hn) (laur x) := by
  let z := HahnSeries.embDomain (widen hn) (laur x)
  have hm (i : ℤ) : z.coeff (widen hn i) = coeff i x :=
    HahnSeries.embDomain_coeff
  have hz {i} (hi : i ∉ Set.range (widen hn)) : z.coeff i = 0 :=
    _root_.HahnSeries.embDomain_of_notMem_range hi
  have hr : RelTB (Set.range z.coeff) := by
    refine (x.relTB.union (.finite (Set.finite_singleton 0))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ Set.range (widen hn)
    · obtain ⟨j, rfl⟩ := hi
      exact .inl ⟨_, (hm j).symm⟩
    · exact .inr (hz hi)
  have ht : ∀ᶠ i in atBot, z.coeff i = 0 := by
    obtain ⟨b, hb⟩ := eventually_atBot.mp x.negative_tail
    filter_upwards [eventually_le_atBot (widen hn b)] with i hi
    by_cases h : i ∈ Set.range (widen hn)
    · obtain ⟨j, rfl⟩ := h
      rw [hm]; exact hb j ((widen hn).le_iff_le.mp hi)
    · exact hz h
  obtain ⟨y, hy⟩ := exists_coeff _ hr ht
  exact ⟨y, by ext i; exact hy i⟩

private def spread (x : Rift p) : Rift p := (pullable hn x).choose

private lemma laur_spread (x : Rift p) :
    laur (spread hn x) = HahnSeries.embDomain (widen hn) (laur x) :=
  (pullable hn x).choose_spec

/-- Pull back along X ↦ Xⁿ. -/
@[no_expose] def pull : Rift p →ₐ[Cp p] Rift p where
  toFun := spread hn
  map_one' := laur_injective (by
    rw [laur_spread, map_one]; exact HahnSeries.embDomain_one _ (mul_zero _))
  map_zero' := laur_injective (by rw [laur_spread, map_zero, HahnSeries.embDomain_zero])
  map_add' _ _ := laur_injective (by rw [laur_spread, map_add, map_add, laur_spread, laur_spread,
    HahnSeries.embDomain_add])
  map_mul' _ _ := laur_injective (by
    rw [laur_spread, map_mul, map_mul, laur_spread, laur_spread]
    exact HahnSeries.embDomain_mul _ (mul_add _) _ _)
  commutes' x := laur_injective (by
    rw [laur_spread, AlgHom.commutes, LaurentSeries.algebraMap_apply]
    change HahnSeries.embDomain (widen hn) (HahnSeries.single (0 : ℤ) x) = _
    rw [HahnSeries.embDomain_single, show widen hn 0 = 0 from mul_zero _]; rfl)

lemma coeff_pull_mul (x : Rift p) (i : ℤ) :
    coeff (n*i) (pull hn x) = coeff i x := by
  change (laur (spread hn x)).coeff (widen hn i) = (laur x).coeff i
  rw [laur_spread, HahnSeries.embDomain_coeff]

lemma coeff_pull_zero (x : Rift p) {i : ℤ} (hi : ¬ (n:ℤ) ∣ i) :
    coeff i (pull hn x) = 0 := by
  change (laur (spread hn x)).coeff i = _
  rw [laur_spread]
  exact _root_.HahnSeries.embDomain_of_notMem_range (by rintro ⟨j, rfl⟩; exact hi ⟨_, rfl⟩)

lemma pull_X : pull hn (X : Rift p) = X ^ n := by
  refine laur_injective ?_
  change laur (spread hn X) = _
  rw [laur_spread, laur_X_pow, ← pow_one X, laur_X_pow, HahnSeries.embDomain_single]
  simp only [Nat.cast_one, show widen hn 1 = n from mul_one _]

lemma norm_pull (x : Rift p) : ‖pull hn x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [norm_le]; intro i
    by_cases hi : (n:ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := hi
      rw [coeff_pull_mul]
      exact x.norm_coeff_le _
    · rw [coeff_pull_zero _ _ hi, norm_zero]
      exact norm_nonneg _
  · rw [norm_le]; intro i
    rw [← coeff_pull_mul hn]
    exact norm_coeff_le ..

lemma pull_smul (g : Gp p) (x : Rift p) :
    pull hn (g • x) = g • pull hn x := by
  ext i
  by_cases hi : (n:ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_pull_mul, coeff_smul, coeff_smul, coeff_pull_mul]
  · rw [coeff_pull_zero _ _ hi, coeff_smul, coeff_pull_zero _ _ hi, smul_zero]

end

lemma pull_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Rift p) :
    pull (Nat.mul_pos hm hn) x = pull hm (pull hn x) := by
  ext i
  by_cases hi : (m:ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_pull_mul hm]
    by_cases hj : (n:ℤ) ∣ j
    · obtain ⟨k, rfl⟩ := hj
      rw [← mul_assoc, ← Nat.cast_mul, coeff_pull_mul, coeff_pull_mul]
    · rw [coeff_pull_zero hn _ hj]
      apply coeff_pull_zero
      rw [Nat.cast_mul]
      rintro ⟨k, h⟩
      rw [mul_assoc] at h
      exact hj ⟨k, mul_left_cancel₀ (by positivity) h⟩
  · rw [coeff_pull_zero hm _ hi]
    apply coeff_pull_zero
    rw [Nat.cast_mul]
    exact fun h => hi ((dvd_mul_right ..).trans h)

lemma pull_one (x : Rift p) : pull (Nat.zero_lt_succ 0) x = x :=
  ext fun i => by simpa using coeff_pull_mul (n := 1) (by decide) x i

/-! ### Slices -/

section
variable {n : ℕ}

private lemma slice_exists (i : Fin n) (x : Rift p) :
    ∃ y, ∀ j, coeff j y = coeff (n*j+i.val) x := by
  refine exists_coeff _ (x.relTB.subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)) ?_
  have hn : (0:ℤ) < n := by have := i.isLt; omega
  obtain ⟨b, hb⟩ := eventually_atBot.mp x.negative_tail
  filter_upwards [eventually_le_atBot ((b - i.val) / n)] with j hj
  apply hb
  have := (Int.le_ediv_iff_mul_le hn).mp hj
  linarith

/-- Read every nth coefficient. -/
@[no_expose] def slice (i : Fin n) (x : Rift p) := (slice_exists i x).choose

lemma coeff_slice (i : Fin n) (x : Rift p) (j : ℤ) :
    coeff j (slice i x) = coeff (n*j+i.val) x :=
  (slice_exists i x).choose_spec _

lemma norm_slice_le (i : Fin n) (x : Rift p) : ‖slice i x‖ ≤ ‖x‖ := by
  rw [norm_le]; intro j
  rw [coeff_slice]
  exact x.norm_coeff_le _

private lemma offset_ne (i k : Fin n) (h : k ≠ i) (j : ℤ) :
    ¬ (n:ℤ) ∣ n * j + i.val - k.val := by
  intro he
  rw [add_sub_assoc, dvd_add_right (dvd_mul_right ..)] at he
  have : (i.val : ℤ) - k.val = 0 := by
    by_contra ht
    have hs : |(i.val : ℤ) - k.val| < n := by rw [abs_lt]; omega
    exact hs.not_ge (Int.le_of_dvd (by positivity) ((dvd_abs ..).mpr he))
  exact h (Fin.ext (by omega))

lemma coeff_cover (hn : 0 < n) (a : Fin n → Rift p) (i : Fin n) (j : ℤ) :
    coeff (n*j+i.val) (∑ k, pull hn (a k) * X ^ k.val) = coeff j (a i) := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [coeff_mul_X_pow, add_sub_cancel_right, coeff_pull_mul]
  · intro k _ h
    rw [coeff_mul_X_pow, coeff_pull_zero _ _ (offset_ne _ _ h _)]

lemma index_cover (hn : 0 < n) (r : ℤ) :
    ∃ i : Fin n, ∃ j : ℤ, r = n*j+i.val := by
  have hlo := Int.emod_nonneg r (show (n:ℤ) ≠ 0 by positivity)
  have hhi := Int.emod_lt_of_pos r (show (0:ℤ) < n by positivity)
  refine ⟨⟨(r % n).toNat, by omega⟩, r / n, ?_⟩
  rw [add_comm]; simpa [Int.toNat_of_nonneg hlo] using (Int.emod_add_mul_ediv r n).symm

lemma cover_slice (hn : 0 < n) (x : Rift p) :
    ∑ i : Fin n, pull hn (slice i x) * X ^ i.val = x := by
  ext r
  obtain ⟨i, j, rfl⟩ := index_cover hn r
  exact (coeff_cover hn (fun i => slice i x) i j).trans (coeff_slice ..)

end

end Rift
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
