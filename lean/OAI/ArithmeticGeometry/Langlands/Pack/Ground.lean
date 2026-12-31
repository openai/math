module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Ground field hypotheses

Internal to the arithmetic argument we treat the real and p-adic cases
in parallel, working over a normed field with some of their basic
properties; see `Ground` and `GoodPhase`.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

variable (K : Type) [NormedField K]

/-- Arch behaviour on integers. -/
def arch : Prop := ∀ z : ℤ, ‖(z : K)‖ = |(z : ℝ)|

/-- Integer behaviour needed for the arithmetic argument. -/
class Ground : Prop where
  small : ¬ arch K → ∀ z : ℤ, ‖(z : K)‖ ≤ 1
  bound : ∀ z : ℤ, z ≠ 0 → 1 ≤ ‖(z : K)‖ * |(z : ℝ)|

theorem arch_real : arch ℝ := fun _ ↦ rfl

private theorem one_abs {z : ℤ} (h : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

instance : Ground ℝ where
  small h := False.elim (h arch_real)
  bound _ h := one_le_mul_of_one_le_of_one_le (one_abs h) (one_abs h)

open Classical in
/-- Size of an integer box, measured in the ground norm. -/
def bump (x : ℝ) := if arch K then x else 1

theorem bump_mul (x y : ℝ) : bump K (x*y) = bump K x * bump K y := by
  unfold bump
  split <;> simp

theorem bump_pow (x : ℝ) (n : ℕ) : bump K (x^n) = bump K x ^ n := by
  unfold bump
  split <;> simp

theorem bump_pos {x : ℝ} (h : 0 < x) : 0 < bump K x := by
  unfold bump; split <;> simp [h]

theorem bump_bounds {x : ℝ} (h : 1 ≤ x) : 1 ≤ bump K x ∧ bump K x ≤ x := by
  unfold bump; split <;> simp [h]

theorem exists_bump_nat (n : ℕ) : ∃ x : K, ‖x‖ = bump K n := by
  unfold bump
  split
  · rename_i ha
    exact ⟨n, by simpa using ha n⟩
  · exact ⟨1, norm_one⟩

section
variable [Ground K]

theorem norm_nat_le_one (ha : ¬ arch K) (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  simpa using Ground.small ha n

theorem int_le_bump {z : ℤ} {x : ℝ} (h : |(z : ℝ)| ≤ x) : ‖(z : K)‖ ≤ bump K x := by
  unfold bump
  split
  · rename_i ha
    exact (ha z).le.trans h
  · exact Ground.small ‹_› _

theorem bump_le_int {z : ℤ} {x : ℝ} (h : |(z : ℝ)| ≤ x) (hz : z ≠ 0) :
    bump K x ≤ ‖(z : K)‖ * x := by
  unfold bump
  split
  · rename_i ha
    rw [ha]
    exact le_mul_of_one_le_left ((abs_nonneg _).trans h) (one_abs hz)
  · exact (Ground.bound (K := K) z hz).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- An n-point mesh. -/
theorem mesh (n : ℕ) (hn : 0 < n) :
    ∃ f : Fin n → K, (∀ i, ‖f i‖ ≤ 1) ∧ ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j) * n := by
  obtain ⟨x,hx⟩ := exists_bump_nat K n
  have hb : 0 < bump K n := bump_pos _ (by positivity)
  refine ⟨fun i ↦ i.val / x, ?_, ?_⟩
  · intro i
    rw [norm_div, hx, div_le_one hb]
    simpa using (int_le_bump K (z := i.val) (x := n) (by
      simp only [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast i.isLt.le))
  · intro i j hij
    rw [dist_eq_norm, ← sub_div, norm_div, hx, div_mul_eq_mul_div, one_le_div hb]
    have hz : (i.val : ℤ) - j.val ≠ 0 := by omega
    have h : |(((i.val : ℤ) - j.val : ℤ) : ℝ)| ≤ n := by
      exact_mod_cast show |(i.val : ℤ) - j.val| ≤ n from abs_le.mpr (by omega)
    simpa using bump_le_int K h hz

end

variable {K}

/-- Nontrivial phase whose kernel has enough periods to give finite
orthogonality. -/
structure GoodPhase (b : PhaseBase K) : Prop where
  lip : ∀ x, ‖b x‖ ≤ ‖x‖
  hit : ∃ (n : ℕ) (x : K), 1 < n ∧ b x = ((n : ℝ)⁻¹ : ℝ)

theorem goodPhase_realBase : GoodPhase realBase where
  lip _ := QuotientAddGroup.norm_mk_le_norm
  hit := ⟨2, _, by decide, rfl⟩

/-- Tuning scalar norms. -/
theorem shell (K : Type) [NontriviallyNormedField K] :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ ≤ r ∧ r ≤ ‖x‖ * d := by
  obtain ⟨u,hu⟩ := NormedField.exists_lt_norm K 1
  have hu' := lt_trans zero_lt_one hu
  refine ⟨_,hu',fun r hr ↦ ?_⟩
  obtain ⟨n,hn₁,hn₂⟩ := exists_mem_Ico_zpow hr hu
  rw [zpow_add_one₀ hu'.ne'] at hn₂
  exact ⟨u ^ n, by rw [norm_zpow]; exact hn₁, by rw [norm_zpow]; exact hn₂.le⟩

end OAI.ArithmeticGeometry.Langlands.Pack
