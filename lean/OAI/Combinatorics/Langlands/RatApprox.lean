module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Compatible rounding along factorial scales

The maps `ratApprox n : ℝ →ₗ[ℚ] ℚ` converge pointwise to the identity,
fix rationals, and each real is eventually approximated on the
`1/(n!)`-mesh. This lets us round arbitrary real parameters into
integer ticks at factorial scales, rigidly respecting addition
(eventually for each pair of inputs).
-/

public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open Filter Topology Module

private lemma hlin : LinearIndepOn ℚ id {(1 : ℝ)} :=
  (linearIndepOn_singleton_iff ℚ).2 one_ne_zero

private def B := Basis.extend hlin

private def approx (n : ℕ) (x : ℝ) : ℚ :=
  ⌊x * (max n 1 : ℕ)⌋ / (max n 1 : ℕ)

/-- Pointwise rational approximation, defined by rounding basis elements. -/
def ratApprox (n : ℕ) : ℝ →ₗ[ℚ] ℚ :=
  B.constr ℚ fun i => approx n (B i)

private lemma eq_approx (n) {x} (hx : x ∈ Set.range B) :
    ratApprox n x = approx n x := by
  rcases hx with ⟨i, rfl⟩
  exact B.constr_basis _ _ _

@[simp]
theorem ratApprox_one (n) : ratApprox n 1 = 1 := by
  have h : 1 ∈ Set.range B := by
    rw [B, Basis.range_extend]
    exact hlin.subset_extend _ rfl
  rw [eq_approx n h, approx, one_mul, Int.floor_natCast, Int.cast_natCast, div_self]
  exact_mod_cast ((le_max_right n 1).trans_lt' Nat.zero_lt_one).ne'

@[simp]
theorem ratApprox_ratCast (n) (q : ℚ) : ratApprox n q = q := by
  simpa using (ratApprox n).map_smul q 1

theorem tendsto_ratApprox (x : ℝ) :
    Tendsto (fun n => (ratApprox n x : ℝ)) atTop (𝓝 x) := by
  induction B.mem_span x using Submodule.span_induction with
  | mem x hx =>
    have ht : Tendsto (fun n : ℕ => x - 1 / n) atTop (𝓝 x) := by
      simpa only [sub_zero] using (tendsto_one_div_atTop_nhds_zero_nat.const_sub x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [eq_approx n hx, approx, max_eq_left hn, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
      exact (Int.sub_one_lt_floor _).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [eq_approx n hx, approx, max_eq_left hn, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, div_le_iff₀ hn']
      exact Int.floor_le _
  | zero => simp
  | add x y _ _ ih jh =>
    simpa only [map_add, Rat.cast_add] using ih.add jh
  | smul q x _ ih =>
    simp only [map_smul, smul_eq_mul, Rat.cast_mul]
    exact ih.const_mul _

private lemma eventually_integer (x : ℝ) : ∀ q : ℚ, ∀ᶠ n : ℕ in atTop,
    ∃ a : ℤ, n.factorial * (q * ratApprox n x) = a := by
  induction B.mem_span x using Submodule.span_induction with
  | mem x hx =>
    intro q
    filter_upwards [eventually_gt_atTop q.den] with n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos (Nat.le_of_lt_succ hn)
      refine ⟨k * q.num * ⌊x * n.succ⌋, ?_⟩
      rw [eq_approx _ hx, approx, max_eq_left n.succ_pos, Nat.factorial_succ, hk]
      rw [Nat.cast_mul, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        ← Rat.den_mul_eq_num]
      have : (n.succ : ℚ) ≠ 0 := by exact_mod_cast n.succ_pos.ne'
      field_simp
  | zero =>
    intro q
    exact Eventually.of_forall fun n => ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    intro q
    filter_upwards [ih q, jh q] with n ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, mul_add, mul_add, ha, hb, Int.cast_add]⟩
  | smul r x _ ih =>
    intro q
    simpa only [map_smul, smul_eq_mul, mul_assoc q] using ih (q*r)

/-- Tick number at factorial scale. -/
def scaledInt (n : ℕ) (x : ℝ) : ℤ := ⌊n.factorial * ratApprox n x⌋

@[simp]
theorem scaledInt_zero (n) : scaledInt n 0 = 0 := by simp [scaledInt]

@[simp]
theorem scaledInt_one (n : ℕ) : scaledInt n 1 = n.factorial := by simp [scaledInt]

theorem eventually_scaledInt_eq (x : ℝ) : ∀ᶠ n : ℕ in atTop,
    (scaledInt n x : ℚ) = n.factorial * ratApprox n x := by
  filter_upwards [eventually_integer x 1] with n ⟨a, ha⟩
  rw [one_mul] at ha
  rw [scaledInt, ha, Int.floor_intCast]

theorem tendsto_scaledInt (x : ℝ) :
    Tendsto (fun n : ℕ => (scaledInt n x : ℝ) / n.factorial) atTop (𝓝 x) := by
  apply (tendsto_ratApprox x).congr'
  filter_upwards [eventually_scaledInt_eq x] with n hn
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  rw [eq_div_iff this, mul_comm]
  exact_mod_cast hn.symm

theorem eventually_scaledInt_add (x y : ℝ) : ∀ᶠ n in atTop,
    scaledInt n (x+y) = scaledInt n x + scaledInt n y := by
  filter_upwards [eventually_scaledInt_eq x, eventually_scaledInt_eq y,
    eventually_scaledInt_eq (x+y)] with n hx hy hxy
  rw [map_add, mul_add, ← hx, ← hy] at hxy
  exact_mod_cast hxy

/-- Natural tick number, for nonnegative inputs. -/
def scaledNat (n : ℕ) (x : ℝ) : ℕ := (scaledInt n x).toNat

@[simp]
theorem scaledNat_zero (n) : scaledNat n 0 = 0 := by simp [scaledNat]

@[simp]
theorem scaledNat_one (n : ℕ) : scaledNat n 1 = n.factorial := by simp [scaledNat]

variable {x y : ℝ}

theorem eventually_scaledNat_eq (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, (scaledNat n x : ℤ) = scaledInt n x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  filter_upwards [(tendsto_scaledInt x).eventually (le_mem_nhds hx)] with n hn
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : (0 : ℝ) ≤ (scaledInt n x : ℝ) := by
    change 0 ≤ _ / (n.factorial : ℝ) at hn
    simpa only [zero_mul] using (le_div_iff₀ this).mp hn
  exact Int.toNat_of_nonneg (by exact_mod_cast h)

theorem tendsto_scaledNat (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (scaledNat n x : ℝ) / n.factorial) atTop (𝓝 x) := by
  apply (tendsto_scaledInt x).congr'
  filter_upwards [eventually_scaledNat_eq hx] with n hn
  rw [← hn, Int.cast_natCast]

theorem eventually_scaledNat_add (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ᶠ n in atTop,
    scaledNat n (x+y) = scaledNat n x + scaledNat n y := by
  filter_upwards [eventually_scaledNat_eq hx, eventually_scaledNat_eq hy,
    eventually_scaledNat_eq (add_nonneg hx hy), eventually_scaledInt_add x y] with n a b c h
  rw [← c, ← a, ← b] at h
  exact_mod_cast h

end OAI.Combinatorics.Langlands
