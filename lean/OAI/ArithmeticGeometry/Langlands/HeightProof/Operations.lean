module

public import OAI.ArithmeticGeometry.Langlands.HeightProof.BaseChange

/-!
# Estimates for heights of sums, products etc.

Reduce to Mathlib by passing to an auxiliary number field.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.HeightProof

open NumberTheory.Langlands

open NumberField Real Finset Height Module

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
variable {ι : Type}

open IntermediateField

lemma common_field (s : Set K) (hs : s.Finite) (hx : ∀ x ∈ s, IsAlgebraic ℚ x) :
    ∃ M : IntermediateField ℚ K, NumberField M ∧ s ⊆ (M : Set K) := by
  have := hs.fintype
  have := finiteDimensional_adjoin fun a ha => (hx a ha).isIntegral
  exact ⟨_, NumberField.of_module_finite ℚ _, subset_adjoin ℚ s⟩

private lemma common_family (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : E →+* K) (y : ι → E), ∀ i ∈ s, x i = f (y i) := by
  classical
  obtain ⟨M, _, hm⟩ := common_field _ (s.finite_toSet.image x)
    (by rintro _ ⟨i, hi, rfl⟩; exact hx i hi)
  refine ⟨M, inferInstance, ‹_›, M.val.toRingHom,
    (fun i => if h : i ∈ s then ⟨x i, hm ⟨i, h, rfl⟩⟩ else 0), ?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  rfl

lemma simple_field {x : K} (hx : IsAlgebraic ℚ x) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : E →+* K) (a : E),
      x = f a ∧ finrank ℚ E = (minpoly ℚ x).natDegree := by
  let M := adjoin ℚ ({x} : Set K)
  have := adjoin.finiteDimensional hx.isIntegral
  exact ⟨M, inferInstance, NumberField.of_module_finite ℚ _, M.val.toRingHom,
    AdjoinSimple.gen ℚ x, rfl, adjoin.finrank hx.isIntegral⟩

lemma deg_pos (E : Type) [Field E] [NumberField E] :
    (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos

lemma degree_mul (x : E) :
    finrank ℚ E * weilHeight x = logHeight₁ x := by
  rw [weilHeight_eq, mul_div_cancel₀ _ (deg_pos E).ne']

lemma zero_of_not_alg (x : K) (hx : ¬ IsAlgebraic ℚ x) : weilHeight x = 0 :=
  proj_tuple_zero _ (fun h => hx (h 0).isAlgebraic)

lemma weilHeight_nonneg (x : K) : 0 ≤ weilHeight x := by
  by_cases hx : IsAlgebraic ℚ x
  · obtain ⟨E, _, _, f, a, rfl, -⟩ := simple_field hx
    rw [weilHeight_map, weilHeight_eq]
    exact div_nonneg (zero_le_logHeight₁ _) (deg_pos E).le
  · exact (zero_of_not_alg _ hx).ge

lemma weilHeight_zero : weilHeight (0 : K) = 0 := by
  rw [← map_zero (algebraMap ℚ K), weilHeight_map, weilHeight_eq, logHeight₁_zero, zero_div]

lemma weilHeight_one : weilHeight (1 : K) = 0 := by
  rw [← map_one (algebraMap ℚ K), weilHeight_map, weilHeight_eq, logHeight₁_one, zero_div]

lemma weilHeight_rat (x : ℚ) : weilHeight x = log ↑(max x.num.natAbs x.den) := by
  simpa [weilHeight_eq] using Rat.logHeight₁_eq_log_max x

lemma weilHeight_natCast (n : ℕ) : weilHeight (n : K) = log n := by
  rcases n.eq_zero_or_pos with h | h
  · simp [h, weilHeight_zero]
  rw [← map_natCast (algebraMap ℚ K), weilHeight_map, weilHeight_rat]
  simp [max_eq_left (show 1 ≤ (n : ℝ) from Nat.one_le_cast.mpr h)]

lemma weilHeight_inv (x : K) : weilHeight x⁻¹ = weilHeight x := by
  by_cases hx : IsAlgebraic ℚ x
  · obtain ⟨E, _, _, f, a, rfl, -⟩ := simple_field hx
    rw [← map_inv₀, weilHeight_map, weilHeight_map,
      weilHeight_eq, weilHeight_eq, logHeight₁_inv]
  · rw [zero_of_not_alg _ hx, zero_of_not_alg]
    exact fun h => hx (by simpa using h.inv)

lemma weilHeight_neg (x : K) : weilHeight (-x) = weilHeight x := by
  by_cases hx : IsAlgebraic ℚ x
  · obtain ⟨E, _, _, f, a, rfl, -⟩ := simple_field hx
    rw [← map_neg, weilHeight_map, weilHeight_map,
      weilHeight_eq, weilHeight_eq, logHeight₁_neg]
  · rw [zero_of_not_alg _ hx, zero_of_not_alg]
    exact fun h => hx (by simpa using h.neg)

lemma weilHeight_pow (x : K) (n : ℕ) : weilHeight (x ^ n) = n * weilHeight x := by
  by_cases hx : IsAlgebraic ℚ x
  · obtain ⟨E, _, _, f, a, rfl, -⟩ := simple_field hx
    rw [← map_pow, weilHeight_map, weilHeight_map,
      weilHeight_eq, weilHeight_eq, logHeight₁_pow, mul_div_assoc]
  · by_cases hn : n = 0
    · simp [hn, weilHeight_one]
    rw [zero_of_not_alg _ hx, mul_zero, zero_of_not_alg]
    exact fun h => hx (h.isIntegral.of_pow (Nat.pos_of_ne_zero hn)).isAlgebraic

lemma weilHeight_prod_le (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    weilHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, weilHeight (x i) := by
  obtain ⟨E, _, _, f, y, hy⟩ := common_family s x hx
  rw [prod_congr rfl hy, ← map_prod, weilHeight_map]
  apply (mul_le_mul_iff_right₀ (deg_pos E)).mp
  rw [degree_mul, mul_sum]
  refine (logHeight₁_prod_le s y).trans_eq (sum_congr rfl fun i hi => ?_)
  rw [hy i hi, weilHeight_map, degree_mul]

lemma weilHeight_sum_le (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    weilHeight (∑ i ∈ s, x i) ≤ (∑ i ∈ s, weilHeight (x i)) + log s.card := by
  obtain ⟨E, _, _, f, y, hy⟩ := common_family s x hx
  rw [sum_congr rfl hy, ← map_sum, weilHeight_map, add_comm]
  apply (mul_le_mul_iff_right₀ (deg_pos E)).mp
  rw [degree_mul, mul_add, mul_sum]
  refine (logHeight₁_sum_le s y).trans_eq ?_
  rw [NumberField.totalWeight_eq_finrank]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [hy i hi, weilHeight_map, degree_mul]

lemma weilHeight_mul_le {x y : K} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x * y) ≤ weilHeight x + weilHeight y := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using weilHeight_prod_le univ ![x, y]
    (by intro i _; fin_cases i; exact hx; exact hy)

lemma weilHeight_div_le {x y : K} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x / y) ≤ weilHeight x + weilHeight y := by
  rw [div_eq_mul_inv, ← weilHeight_inv y]
  exact weilHeight_mul_le hx hy.inv

lemma weilHeight_add_le {x y : K} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x + y) ≤ weilHeight x + weilHeight y + log 2 := by
  simpa [Fin.sum_univ_two] using weilHeight_sum_le univ ![x, y]
    (by intro i _; fin_cases i; exact hx; exact hy)

lemma weilHeight_sub_le {x y : K} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    weilHeight (x - y) ≤ weilHeight x + weilHeight y + log 2 := by
  rw [sub_eq_add_neg, ← weilHeight_neg y]
  exact weilHeight_add_le hx hy.neg

lemma weilHeight_denom {x : K} (hx : IsAlgebraic ℚ x) :
    ∃ n : ℕ, 0 < n ∧ n ≤ exp ((minpoly ℚ x).natDegree * weilHeight x) ∧
      IsIntegral ℤ ((n : K) * x) := by
  obtain ⟨E, _, _, f, a, rfl, hd⟩ := simple_field hx
  obtain ⟨n, hn, hle, hi⟩ := exists_nat_le_mulHeight₁ a
  rw [← hd, weilHeight_map, degree_mul, logHeight₁_eq_log_mulHeight₁, exp_log (mulHeight₁_pos _)]
  refine ⟨n, Nat.pos_of_ne_zero hn, hle, ?_⟩
  rw [← map_natCast f, ← map_mul]
  exact hi.map f.toIntAlgHom

end OAI.ArithmeticGeometry.Langlands.HeightProof
