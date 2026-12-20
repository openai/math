module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlagSum

/-!
# Supporting linear forms for width
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

variable [Fintype ι] (s : C.Stack ι) [C.Length] [C.Complete]

theorem width_dil {a : ℝ} (ha : 0 ≤ a) (x : s.total.Flag) (c : ι → ℝ) :
    s.width (dil a x) c = a * s.width x c := by
  rw [width, width, pair_dil_left ha, pair_dil_left ha]
  ring

theorem sum_d1_gradeFlag [LinearOrder ι] (x y : s.total.Flag) :
    ∑ i, d1 (s.gradeFlag x i) (s.gradeFlag y i) ≤ d1 x y := by
  simpa only [gradedFlag, d1_eq, gap_boxFlag, one_mul, Finset.sum_add_distrib]
    using s.via_gradedFlag.d1_map_le x y

/-- A majorant for charge pairing, linear in the charge. -/
def gradeForm [LinearOrder ι] (x : s.total.Flag) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ i, c i * len (s.gradeFlag x i)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

private theorem majorant (c : ι → ℝ) :
    ∃ L : s.total.Flag → (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ x, L x c = pair x (s.chargeFlag c)) ∧
      (∀ x r, pair x (s.chargeFlag r) ≤ L x r) ∧
      (∀ x y r, |L x r - L y r| ≤ ‖r‖ * d1 x y) := by
  let f (i : ι) := toLex (-c i, Fintype.equivFin ι i)
  let : LinearOrder ι := LinearOrder.lift' f (fun i j e =>
    (Fintype.equivFin ι).injective (congrArg (fun z => (ofLex z).2) e))
  have anti : Antitone c := by
    intro i j h
    change f i ≤ f j at h
    by_contra! k
    exact not_lt.mpr h (Prod.Lex.left _ _ (neg_lt_neg k))
  refine ⟨s.gradeForm, fun x => (s.pair_chargeFlag_eq x anti).symm,
    s.pair_chargeFlag_le, fun x y r => ?_⟩
  change |∑ i, r i * _ - ∑ i, r i * _| ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.sum_d1_gradeFlag x y) (norm_nonneg r))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (r i)]
  exact mul_le_mul (norm_le_pi_norm r i) (abs_sub_le_d1 ..) (abs_nonneg _) (norm_nonneg r)

theorem exists_width_support (c : ι → ℝ) :
    ∃ L : s.total.Flag → (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ x, L x c = s.width x c) ∧
      (∀ x r, L x r ≤ s.width x r) ∧
      (∀ x y r, |L x r - L y r| ≤ 2 * ‖r‖ * d1 x y) := by
  obtain ⟨A, ea, a, la⟩ := s.majorant c
  obtain ⟨B, eb, b, lb⟩ := s.majorant (-c)
  refine ⟨fun x => B x - A x, fun x => ?_, fun x r => ?_, fun x y r => ?_⟩
  · rw [LinearMap.sub_apply, width, ← ea, ← eb, map_neg]
    ring
  · rw [LinearMap.sub_apply, width]
    have h := b x (-r)
    rw [map_neg] at h
    linarith [a x r]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply]
    exact abs_le.mpr ⟨by linarith [abs_le.mp (la x y r), abs_le.mp (lb x y r)],
      by linarith [abs_le.mp (la x y r), abs_le.mp (lb x y r)]⟩

theorem width_d1 (x y : s.total.Flag) (c : ι → ℝ) :
    |s.width x c - s.width y c| ≤ 2 * ‖c‖ * d1 x y := by
  obtain ⟨_, e, _, h⟩ := s.exists_width_support c
  rw [← e, ← e]
  exact h x y c

open scoped BigOperators NNRat

theorem width_expect (x : s.total.Flag) {κ : Type*} (A : Finset κ) (c : κ → ι → ℝ) :
    s.width x (𝔼 k ∈ A, c k) ≤ 𝔼 k ∈ A, s.width x (c k) := by
  obtain ⟨L,e,l,_⟩ := s.exists_width_support (𝔼 k ∈ A, c k)
  rw [← e]
  exact le_trans (map_expect ((L x).restrictScalars ℚ≥0) c A).le
    (Finset.expect_le_expect fun k _ => l x (c k))


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
