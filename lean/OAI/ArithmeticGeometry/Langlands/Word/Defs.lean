module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Local coefficient words

`Word K n` models letters modulo `p^n` in local field coefficients,
`p =` residue characteristic (not the uniformizer).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (n : ℕ)

/-- Kernel of reduction to `Word K n`. -/
def Word.ideal : Ideal (integers K) := Ideal.span {((resChar K).val : integers K) ^ n}

/-- Integers of local field `K` modulo `p^n`, where `p =` residue characteristic. -/
def Word : Type := integers K ⧸ Word.ideal K n

namespace Word

instance : CommRing (Word K n) := inferInstanceAs (CommRing (integers K ⧸ ideal K n))

instance : Algebra (integers K) (Word K n) :=
  inferInstanceAs (Algebra (integers K) (integers K ⧸ ideal K n))

instance : TopologicalSpace (Word K n) := ⊥
instance : DiscreteTopology (Word K n) := ⟨rfl⟩

variable {K}
local notation "p" => (resChar K : ℕ)

/-- Canonical reduction. -/
def mk : integers K →+* Word K n := Ideal.Quotient.mk _

@[simp]
theorem algebraMap_eq_mk : algebraMap (integers K) (Word K n) = mk n := rfl

variable {n} {k m : ℕ}

theorem mk_surjective : Function.Surjective (mk n (K := K)) :=
  Ideal.Quotient.mk_surjective

/-- Any lift back to integers. -/
def out : Word K n → integers K := Function.surjInv mk_surjective

@[simp]
theorem mk_out (x : Word K n) : mk n (out x) = x :=
  Function.surjInv_eq _ _

theorem mk_eq_iff_dvd {x y : integers K} : mk n x = mk n y ↔ (p : integers K) ^ n ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem mk_eq {x y : integers K} :
    mk n x = mk n y ↔ ‖(x : K) - (y : K)‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  have iff (a b : integers K) : a ∣ b ↔ ‖(b : K)‖ ≤ ‖(a : K)‖ :=
    (Valuation.valuationSubring.integers NormedField.valuation).dvd_iff_le
  rw [mk_eq_iff_dvd, iff]
  simp [norm_resChar, inv_pow]

theorem mk_eq_zero {x : integers K} : mk n x = 0 ↔ ‖(x : K)‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  rw [← map_zero (mk n (K := K)), mk_eq]
  simp

theorem pow_eq_zero : (p : Word K n) ^ n = 0 := by
  rw [← map_natCast (mk n), ← map_pow, ← map_zero (mk n), mk_eq_iff_dvd, sub_zero]

@[fun_prop]
theorem continuous_mk : Continuous (mk n (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hp : 0 < p := (resChar K).prop.pos
  have hr : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [mk_eq, ← dist_eq_norm_sub]
  exact (Metric.mem_ball.mp hy).le

instance : Fintype (Word K n) := by
  have hc := (isCompact_range (continuous_mk (n := n) (K := K))).finite_of_discrete
  rw [mk_surjective.range_eq] at hc
  have : Finite (Word K n) := Set.finite_univ_iff.mp hc
  exact Fintype.ofFinite _

theorem smul_eq (a : integers K) (x : Word K n) : a • x = mk n a * x :=
  Algebra.smul_def _ _

theorem ideal_anti (h : m ≤ n) : ideal K n ≤ ideal K m :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)

/-- Reduction to fewer digits. -/
def reduce (h : m ≤ n) : Word K n →ₐ[integers K] Word K m :=
  Ideal.Quotient.factorₐ _ (ideal_anti h)

@[simp]
theorem reduce_mk (h : m ≤ n) (x : integers K) : reduce h (mk n x) = mk m x := rfl

@[simp]
theorem reduce_reduce (h₁ : k ≤ m) (h₂ : m ≤ n) (x : Word K n) :
    reduce h₁ (reduce h₂ x) = reduce (h₁.trans h₂) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  simp only [reduce_mk]

@[simp]
theorem reduce_refl (x : Word K n) : reduce le_rfl x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rfl

theorem reduce_surjective (h : m ≤ n) : Function.Surjective (reduce h (K := K)) := by
  intro x
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact ⟨mk n x, rfl⟩

end Word

end OAI.ArithmeticGeometry.Langlands
