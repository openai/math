module

public import OAI.Analysis.Langlands.ResidueCore

/-! Residue as a total operation, sending non-moderate arguments to zero. -/

public section
noncomputable section

namespace OAI.Analysis.Langlands.ScaleRes

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Residue at the scale `s`; zero if input is not moderate. -/
def res (s : K) (x : K) : ScaleRes s :=
  open Classical in if h : Moderate s x then map s ⟨x,h⟩ else 0

variable {s x y : K}

lemma res_eq_map (hx : Moderate s x) : res s x = map s ⟨x,hx⟩ := by rw [res, dite_eq_left hx]

lemma res_coe (x : moderateRing s) : res s x = map s x := res_eq_map x.2

lemma res_of_not (hx : ¬ Moderate s x) : res s x = 0 := by rw [res, dite_eq_right hx]

lemma exists_res_eq (a : ScaleRes s) : ∃ x, Moderate s x ∧ res s x = a := by
  obtain ⟨x, rfl⟩ := map_surjective s a
  exact ⟨x, x.2, res_coe x⟩

lemma res_le_res (hx : Moderate s x) (hy : Moderate s y) (h : x ≤ y) :
    res s x ≤ res s y := by
  rw [res_eq_map hx, res_eq_map hy]
  exact map_mono s h

lemma res_eq_zero (hx : Moderate s x) : res s x = 0 ↔ Negligible s x := by
  rw [res_eq_map hx]; exact map_eq_zero ..

@[simp] lemma res_zero : res s 0 = 0 := by
  rw [res_eq_map moderate_zero]; exact map_zero (map s)

@[simp] lemma res_one : res s 1 = 1 := by
  rw [res_eq_map moderate_one]; exact map_one (map s)

@[simp] lemma res_natCast (n : ℕ) : res s n = n := by
  rw [res_eq_map (limited_natCast n).moderate]; exact map_natCast (map s) n

@[simp] lemma res_ofNat (n : ℕ) [n.AtLeastTwo] : res s ofNat(n) = ofNat(n) := res_natCast n

@[simp] lemma res_intCast (n : ℤ) : res s n = n := by
  rw [res_eq_map (limited_intCast n).moderate]; exact map_intCast (map s) n

lemma res_nonneg (hx : 0 ≤ x) : 0 ≤ res s x := by
  by_cases hm : Moderate s x
  · rw [← res_zero (s := s)]
    exact res_le_res moderate_zero hm hx
  · exact (res_of_not hm).ge

@[simp] lemma res_neg (x : K) : res s (-x) = -res s x := by
  by_cases hm : Moderate s x
  · rw [res_eq_map hm.neg, res_eq_map hm]
    exact map_neg (map s) ⟨x,hm⟩
  · rw [res_of_not hm, res_of_not (moderate_neg.not.mpr hm), neg_zero]

@[simp] lemma res_abs (x : K) : res s |x| = |res s x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (res_nonneg h)]
  · rw [abs_of_nonpos h, ← abs_neg (res s x), ← res_neg,
      abs_of_nonneg (res_nonneg (neg_nonneg.mpr h))]

lemma res_add (hx : Moderate s x) (hy : Moderate s y) :
    res s (x + y) = res s x + res s y := by
  rw [res_eq_map (hx.add hy), res_eq_map hx, res_eq_map hy]
  exact map_add (map s) ⟨x,hx⟩ ⟨y,hy⟩

lemma res_sub (hx : Moderate s x) (hy : Moderate s y) :
    res s (x - y) = res s x - res s y := by
  rw [res_eq_map (hx.sub hy), res_eq_map hx, res_eq_map hy]
  exact map_sub (map s) ⟨x,hx⟩ ⟨y,hy⟩

lemma res_mul (hx : Moderate s x) (hy : Moderate s y) :
    res s (x * y) = res s x * res s y := by
  rw [res_eq_map (hx.mul hy), res_eq_map hx, res_eq_map hy]
  exact map_mul (map s) ⟨x,hx⟩ ⟨y,hy⟩

lemma res_eq (hx : Moderate s x) (hy : Moderate s y) :
    res s x = res s y ↔ Negligible s (x-y) := by
  rw [← res_eq_zero (hx.sub hy), res_sub hx hy, sub_eq_zero]

lemma res_le (hx : Moderate s x) (hy : Moderate s y) :
    res s x ≤ res s y ↔ Negligible s (max (x-y) 0) := by
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact iff_of_true (res_le_res hx hy h) negligible_zero
  · rw [max_eq_left (sub_nonneg.mpr h), ← res_eq hx hy]
    exact ⟨fun g => le_antisymm g (res_le_res hy hx h), le_of_eq⟩

@[simp] lemma res_inv (x : K) : res s x⁻¹ = (res s x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hm : Moderate s x
  · by_cases hn : Moderate s x⁻¹
    · exact eq_inv_of_mul_eq_one_left (by rw [← res_mul hn hm, inv_mul_cancel₀ hx, res_one])
    · rw [res_of_not hn, (res_eq_zero hm).mpr ((negligible_iff hx).mpr hn), inv_zero]
  · have hn := (negligible_inv hx).mpr hm
    rw [res_of_not hm, (res_eq_zero hn.moderate).mpr hn, inv_zero]

lemma res_div (hx : Moderate s x) (hy : ¬ Negligible s y) :
    res s (x / y) = res s x / res s y := by
  rw [div_eq_mul_inv, res_mul hx (moderate_inv hy), res_inv, div_eq_mul_inv]

@[simp] lemma res_pow (x : K) (n : ℕ) : res s (x^n) = res s x ^ n := by
  by_cases hx : Moderate s x
  · rw [res_eq_map (hx.pow n), res_eq_map hx]
    exact map_pow (map s) ⟨x,hx⟩ n
  cases n with
  | zero => simp
  | succ n =>
    have h := huge_abs.mpr (not_moderate.mp hx).not_limited
    have b : |x| ≤ |x^(n+1)| := by
      rw [abs_pow, pow_succ]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h.one_lt.le)
    rw [res_of_not hx, zero_pow (Nat.succ_ne_zero _)]
    exact res_of_not fun g => hx (g.of_abs_le b)

@[simp] lemma res_zpow (x : K) (n : ℤ) : res s (x^n) = res s x ^ n := by
  cases n <;> simp

@[simp] lemma res_ratCast (q : ℚ) : res s q = q := by
  rw [Rat.cast_def, div_eq_mul_inv, res_mul (limited_intCast _).moderate,
    res_intCast, res_inv, res_natCast, ← div_eq_mul_inv, ← Rat.cast_def]
  apply Limited.moderate
  simpa using (limited_ratCast (K := K) (q.den : ℚ)⁻¹)

end OAI.Analysis.Langlands.ScaleRes
