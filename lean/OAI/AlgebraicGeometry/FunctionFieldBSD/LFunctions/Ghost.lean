module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Defs

/-! # Ghost coordinates -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] (L M : PolyFrac R)

@[simp] lemma num_one : (1 : PolyFrac R).num = 1 := rfl
@[simp] lemma den_one : (1 : PolyFrac R).den = 1 := rfl
@[simp] lemma num_mul : (L * M).num = L.num * M.num := rfl
@[simp] lemma den_mul : (L * M).den = L.den * M.den := rfl
@[simp] lemma num_inv : (L⁻¹).num = L.den := rfl
@[simp] lemma den_inv : (L⁻¹).den = L.num := rfl
@[simp] lemma num_map (i : R →+* S) : (L.map i).num = L.num.map i := rfl
@[simp] lemma den_map (i : R →+* S) : (L.map i).den = L.den.map i := rfl

lemma constant_den : constantCoeff (L.den : R⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, L.den0]

lemma den_unit : IsUnit (L.den : R⟦X⟧) := by
  rw [isUnit_iff_constantCoeff, L.constant_den]; exact isUnit_one

lemma series_den : L.series * (L.den : R⟦X⟧) = L.num := by
  rw [series,mul_assoc, invOfUnit_mul _ _ L.constant_den, mul_one]

lemma eq_series (F : R⟦X⟧) : F = L.series ↔ F * L.den = L.num := by
  rw [← L.series_den]
  exact ⟨fun h => by rw [h], L.den_unit.mul_right_cancel⟩


lemma cross_iff : L.Cross M ↔ L.series = M.series := by
  rw [eq_series M, Cross, ← (Polynomial.coe_injective R).eq_iff,
    Polynomial.coe_mul, Polynomial.coe_mul, ← L.series_den, mul_right_comm]
  exact ⟨L.den_unit.mul_right_cancel, fun h => by rw [h]⟩

@[simp] lemma constant_series : constantCoeff L.series = 1 := by
  rw [series,map_mul,constantCoeff_invOfUnit, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero,L.num0]
  simp

lemma series_unit : IsUnit L.series := by
  rw [isUnit_iff_constantCoeff, constant_series]
  exact isUnit_one

@[simp] lemma series_ofPoly (P : Polynomial R) (h) :
    (ofPoly P h).series = P := by
  symm
  simp [eq_series,ofPoly]

@[simp] lemma series_one : (1 : PolyFrac R).series = 1 := by
  symm
  simp [eq_series]

@[simp] lemma series_mul : (L * M).series = L.series * M.series := by
  symm
  rw [eq_series, den_mul, num_mul, Polynomial.coe_mul, Polynomial.coe_mul,
    mul_mul_mul_comm, L.series_den, M.series_den]

lemma series_inv : L.series * (L⁻¹).series = 1 := by
  rw [← series_mul, ← series_one, ← cross_iff]
  simp [Cross,mul_comm]

lemma logDer_mul_series : L.logDer * L.series = derivative (R := R) L.series := by
  rw [logDer,mul_assoc,mul_comm _ L.series,series_inv,mul_one]

lemma logDer_mul : (L * M).logDer = L.logDer + M.logDer := by
  apply (L * M).series_unit.mul_right_cancel
  rw [logDer_mul_series,series_mul,(derivative (R := R)).leibniz, ← L.logDer_mul_series, ← M.logDer_mul_series,
    smul_eq_mul,smul_eq_mul]
  ring


lemma logDer_congr (h : L.series = M.series) : L.logDer = M.logDer := by
  apply L.series_unit.mul_right_cancel
  rw [logDer_mul_series,h,logDer_mul_series]

lemma Cross.ghost_eq {L M : PolyFrac R} (h : L.Cross M) (n : ℕ) : L.ghost n = M.ghost n := by
  rw [ghost,ghost,logDer_congr L M ((cross_iff ..).mp h)]

@[simp] lemma ghost_zero : L.ghost 0 = 0 := by simp [ghost]

lemma ghost_succ (n : ℕ) : L.ghost (n+1) = coeff n L.logDer := coeff_succ_X_mul ..

@[simp] lemma ghost_mul (n : ℕ) : (L * M).ghost n = L.ghost n + M.ghost n := by
  rw [ghost,logDer_mul,mul_add,map_add]
  rfl

@[simp] lemma ghost_one (n : ℕ) : (1 : PolyFrac R).ghost n = 0 := by
  simp [ghost,logDer]

@[simp] lemma ghost_inv (n : ℕ) : (L⁻¹).ghost n = -L.ghost n := by
  rw [eq_neg_iff_add_eq_zero, ← ghost_mul, ← ghost_one]
  apply Cross.ghost_eq
  simp [Cross,mul_comm]

lemma ghost_prod {ι : Type*} (s : Finset ι) (f : ι → PolyFrac R) (n : ℕ) :
    (∏ i ∈ s, f i).ghost n = ∑ i ∈ s, (f i).ghost n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h hs => rw [Finset.prod_insert h, ghost_mul,hs,Finset.sum_insert h]


lemma series_map (i : R →+* S) :
    (L.map i).series = L.series.map i := by
  have aux (P : Polynomial R) :
      (P.map i : S⟦X⟧) = (P : R⟦X⟧).map i := by ext; simp
  symm
  rw [eq_series,den_map,num_map,aux,aux,← map_mul,L.series_den]

lemma ghost_map (i : R →+* S) (n : ℕ) :
    (L.map i).ghost n = i (L.ghost n) := by
  have h : (L.map i).logDer = L.logDer.map i := by
    apply (L.map i).series_unit.mul_right_cancel
    rw [logDer_mul_series,series_map,← map_mul,L.logDer_mul_series]
    ext
    simp [coeff_derivative]
  cases n with
  | zero => simp
  | succ n => rw [ghost_succ,h,coeff_map,ghost_succ]

/-- Newton recurrence. -/
lemma ghost_recurrence (n : ℕ) :
    coeff (n+1) L.series * (n+1 : R) =
      ∑ ij ∈ Finset.antidiagonal n, L.ghost (ij.1+1) * coeff ij.2 L.series := by
  simp only [ghost_succ]
  rw [← coeff_mul,logDer_mul_series,coeff_derivative]


lemma cross_of_ghost [CharZero R] [IsDomain R]
    (h : ∀ n, 0 < n → L.ghost n = M.ghost n) : L.Cross M := by
  rw [cross_iff]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      apply mul_right_cancel₀ (show (n+1 : R) ≠ 0 by
        exact_mod_cast Nat.succ_ne_zero n)
      rw [ghost_recurrence,ghost_recurrence]
      apply Finset.sum_congr rfl
      intro ij hmem
      rw [Finset.mem_antidiagonal] at hmem
      rw [h _ (Nat.succ_pos _), ih ij.2 (by omega)]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
