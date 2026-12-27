module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Ratio

/-!
# Equalities up to scalars

Used with rational scales (between periods) and algebraic scales
(in the rank and transcendence arguments).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

/-- Equal up to a nonzero factor from F. -/
def Scaled (F : Type*) [Field F] [Algebra F K] (x y : K) : Prop :=
  ∃ a : F, a ≠ 0 ∧ x = algebraMap F K a * y

namespace Scaled

variable {x y z w : K}

@[refl]
lemma refl (x : K) : Scaled F x x :=
  ⟨1, one_ne_zero, by simp⟩

lemma of_eq (h : x = y) : Scaled F x y := h ▸ refl _

@[symm]
lemma symm (h : Scaled F x y) : Scaled F y x := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

@[trans]
lemma trans (h : Scaled F x y) (g : Scaled F y z) : Scaled F x z := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨a * b, mul_ne_zero ha hb, by rw [map_mul, mul_assoc]⟩

instance : Trans (Scaled F (K := K)) (Scaled F) (Scaled F) where
  trans := trans

lemma ne (h : Scaled F x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := h
  exact mul_ne_zero ((map_ne_zero _).mpr ha) hy

lemma map (a : F) (ha : a ≠ 0) : Scaled F (algebraMap F K a) 1 :=
  ⟨a, ha, by simp⟩

lemma of_map {a : F} (hx : x ≠ 0) (h : x = algebraMap F K a) : Scaled F x 1 :=
  h.symm ▸ map a ((map_ne_zero (algebraMap F K)).mp (h ▸ hx))

lemma mul (h : Scaled F x y) (g : Scaled F z w) : Scaled F (x * z) (y * w) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨a * b, mul_ne_zero ha hb, by rw [map_mul]; ring⟩

lemma mul_left (h : Scaled F x y) (z : K) : Scaled F (z * x) (z * y) :=
  (refl z).mul h

lemma mul_right (h : Scaled F x y) (z : K) : Scaled F (x * z) (y * z) :=
  h.mul (refl z)

lemma inv (h : Scaled F x y) : Scaled F x⁻¹ y⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, inv_ne_zero ha, by rw [map_inv₀, mul_inv]⟩

lemma div (h : Scaled F x y) (g : Scaled F z w) : Scaled F (x / z) (y / w) := by
  simpa [div_eq_mul_inv] using h.mul g.inv

lemma mul_cancel (h : Scaled F (x * z) (y * w)) (g : Scaled F z w) (hw : w ≠ 0) :
    Scaled F x y := by
  simpa [g.ne hw, hw] using h.div g

lemma pow (h : Scaled F x y) (n : ℕ) : Scaled F (x ^ n) (y ^ n) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a ^ n, pow_ne_zero _ ha, by rw [map_pow, mul_pow]⟩

lemma zpow (h : Scaled F x y) (n : ℤ) : Scaled F (x ^ n) (y ^ n) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a ^ n, zpow_ne_zero _ ha, by rw [map_zpow₀, mul_zpow]⟩

lemma prod {u v : ι → K} (s : Finset ι) (h : ∀ i ∈ s, Scaled F (u i) (v i)) :
    Scaled F (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl (F := F) (1 : K))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma nat (n : ℕ) (h : (n : K) ≠ 0) : Scaled F (n : K) 1 :=
  of_map h (map_natCast (algebraMap F K) n).symm

lemma neg_self (x : K) : Scaled F (-x) x :=
  ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp⟩

lemma abs_self [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    Scaled F |x| x := by
  rcases abs_choice x with h | h
  · exact of_eq h
  · exact h.symm ▸ neg_self x

lemma mem (h : Scaled F x y) (L : IntermediateField F K) (hy : y ∈ L) : x ∈ L := by
  obtain ⟨a, _, rfl⟩ := h
  exact L.mul_mem (L.algebraMap_mem _) hy

lemma mem_iff (h : Scaled F x y) (L : IntermediateField F K) : x ∈ L ↔ y ∈ L :=
  ⟨h.symm.mem L, h.mem L⟩

end Scaled

/-! ## Rational scalings -/

lemma Scaled.rat_iff {x y : ℝ} :
    Scaled ℚ x y ↔ ∃ q : ℚ, q ≠ 0 ∧ x = q * y := by
  simp [Scaled]

lemma Scaled.isRat {x : ℝ} (h : Scaled ℚ x 1) : IsRat x := by
  obtain ⟨q, _, rfl⟩ := Scaled.rat_iff.mp h
  exact ⟨q, by simp⟩

lemma IsRat.scaled {x : ℝ} (h : IsRat x) (hne : x ≠ 0) : Scaled ℚ x 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Scaled.rat_iff]
  exact ⟨q, by exact_mod_cast hne, by simp⟩

lemma Scaled.div_isRat {x y : ℝ} (h : Scaled ℚ x y) (hy : y ≠ 0) : IsRat (x / y) := by
  apply isRat
  simpa [hy] using h.div (refl y)

lemma IsRat.scaled_of_div {x y : ℝ} (h : IsRat (x / y)) (hx : x ≠ 0) (hy : y ≠ 0) :
    Scaled ℚ x y := by
  simpa [div_mul_cancel₀ _ hy] using (h.scaled (div_ne_zero hx hy)).mul_right y

lemma Scaled.complex {x y : ℝ} (h : Scaled ℚ x y) : Scaled Qbar (x : ℂ) y := by
  obtain ⟨q, hq, rfl⟩ := rat_iff.mp h
  refine ⟨q, by exact_mod_cast hq, ?_⟩
  rw [map_ratCast]
  norm_cast

lemma Scaled.of_algebraic {x : ℂ} (hx : x ≠ 0) (h : IsAlgebraic ℚ x) :
    Scaled Qbar x 1 :=
  of_map (a := (⟨x, mem_algebraicClosure_iff.mpr h⟩ : Qbar)) hx rfl

lemma Scaled.of_algebraicReal {x : ℝ} (hx : x ≠ 0) (h : IsAlgebraic ℚ x) :
    Scaled Qbar (x : ℂ) 1 :=
  of_algebraic (by exact_mod_cast hx)
    (h.isIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ)).isAlgebraic

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
