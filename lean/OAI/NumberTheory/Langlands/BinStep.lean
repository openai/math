module

public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rounding scores

Finite-step score approximants by rounding on finer bounded meshes. Closed
upper levels of the approximants are closed upper levels of the original
score, or extremes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory Set Filter Topology

/-- Clip to [-n,n], round down to step 1/(n+1). -/
def roundDown (n : ℕ) (x : ℝ) : ℝ :=
  ⌊max (- (n : ℝ)) (min n x) * (n + 1)⌋ / ((n : ℝ) + 1)

theorem monotone_roundDown (n : ℕ) : Monotone (roundDown n) := by
  intro x y h
  unfold roundDown
  gcongr

theorem finite_range_roundDown (n : ℕ) : (range (roundDown n)).Finite := by
  apply ((finite_Icc ⌊- (n : ℝ) * (n + 1)⌋ ⌊(n : ℝ) * (n + 1)⌋).image
    (fun k : ℤ => (k : ℝ) / ((n : ℝ) + 1))).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨_,⟨?_,?_⟩,rfl⟩
  · gcongr; exact le_max_left ..
  · gcongr; exact max_le (by linarith) (min_le_left ..)

theorem roundDown_tight (n : ℕ) (x : ℝ) :
    let y := max (- (n : ℝ)) (min n x)
    y - 1 / ((n : ℝ) + 1) < roundDown n x ∧ roundDown n x ≤ y := by
  intro y
  change _ < (⌊y * (n + 1)⌋ : ℝ) / _ ∧ (⌊y * (n + 1)⌋ : ℝ) / _ ≤ y
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨Int.lt_floor_add_one _, Int.floor_le _⟩

theorem sub_roundDown (n : ℕ) (x : ℝ) :
    |roundDown n x - x| ≤ |x| + 1 := by
  obtain ⟨hl,hr⟩ := roundDown_tight n x
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [abs_le]
  grind

theorem tendsto_roundDown (x : ℝ) :
    Tendsto (fun n => roundDown n x) atTop (𝓝 x) := by
  have h : ∀ᶠ n : ℕ in atTop,
      x - 1 / ((n : ℝ) + 1) ≤ roundDown n x ∧ roundDown n x ≤ x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    obtain ⟨hl,hr⟩ := abs_le.mp hn
    obtain ⟨h₁,h₂⟩ := roundDown_tight n x
    simpa [min_eq_right hr, max_eq_right hl] using And.intro h₁.le h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (h.mono fun n hn => hn.1) (h.mono fun n hn => hn.2)
  simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem roundDown_ge_iff (n : ℕ) (x t : ℝ) :
    t ≤ roundDown n x ↔
      ((⌈t * (n + 1)⌉ : ℤ) : ℝ) / (n + 1) ≤ max (- (n : ℝ)) (min n x) := by
  rw [roundDown, le_div_iff₀ (by positivity), ← Int.ceil_le, Int.le_floor,
    div_le_iff₀ (by positivity)]

variable {L : Type*} [CompleteLattice L] (F : Score L)

/-- Finite-step approximation. -/
def binStep (n : ℕ) : Score L :=
  F.map (roundDown n) (monotone_roundDown n)

variable [Ranked L] [CutOK L]

theorem finiteStep_map {φ : ℝ → ℝ} (hφ : Monotone φ)
    (h : (range φ).Finite) : (F.map φ hφ).FiniteStep := by
  classical
  let := h.fintype
  apply (finite_range (fun s : Set (range φ) => F.grid.cut (rangeFactorization φ ⁻¹' s))).subset
  rintro _ ⟨t,rfl⟩
  exact ⟨{x | t ≤ x.val}, (F.realizes.map φ hφ).cut_ge t⟩

theorem finiteStep_binStep (n : ℕ) : (F.binStep n).FiniteStep :=
  F.finiteStep_map _ (finite_range_roundDown n)

theorem ge_binStep (n : ℕ) (t : ℝ) :
    let x : ℝ := ⌈t * (n + 1)⌉ / ((n : ℝ) + 1)
    (F.binStep n).ge t =
    if x ≤ -(n : ℝ) then ⊤
    else if x ≤ n then F.ge x
    else ⊥ := by
  intro x
  rw [binStep, ← (F.realizes.map (roundDown n) (monotone_roundDown n)).cut_ge t]
  have hx : x = ⌈t * (n + 1)⌉ / ((n : ℝ) + 1) := rfl
  by_cases h : x ≤ -(n : ℝ)
  · simp [roundDown_ge_iff, ← hx, h]
  by_cases h' : x ≤ n
  · simpa [roundDown_ge_iff, ← hx, h, h'] using F.realizes.cut_ge x
  · simp [roundDown_ge_iff, ← hx, h, h']

theorem tendsto_d2_binStep (h : F.L2) :
    Tendsto (fun n => (F.binStep n).d2 F) atTop (𝓝 0) := by
  simp_rw [binStep, (F.realizes.map _ _).d2 F.realizes, F.law_grid]
  suffices Tendsto (fun n => ∫ x, (roundDown n x - x)^2 ∂F.law) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂F.law)) by
    simpa using this.sqrt
  apply tendsto_integral_of_dominated_convergence (fun x => 2 * (x^2 + 1))
  · intro n
    exact (((monotone_roundDown n).measurable.sub measurable_id').pow_const 2).aestronglyMeasurable
  · exact (Integrable.add h (integrable_const _)).const_mul 2
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      calc
        _ ≤ (|x| + 1)^2 := by gcongr; exact sub_roundDown n x
        _ ≤ 2 * (x^2 + 1) := by nlinarith [sq_abs x, sq_nonneg (|x|-1)]
  · exact Eventually.of_forall fun x => by
      simpa using ((tendsto_roundDown x).sub_const x).pow 2

end OAI.NumberTheory.Langlands.Score

namespace OAI.NumberTheory.Langlands.Score2

open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score2 L)

/-- Finite-step approximation. -/
def binApprox (n : ℕ) : Score2 L :=
  ⟨F.binStep n, (F.finiteStep_binStep n).bounded.l2⟩

@[simp] theorem toScore_binApprox (n : ℕ) : (F.binApprox n).toScore = F.binStep n := rfl

theorem tendsto_binApprox : Tendsto F.binApprox atTop (𝓝 F) :=
  tendsto_iff_dist_tendsto_zero.mpr (F.tendsto_d2_binStep F.l2)

end OAI.NumberTheory.Langlands.Score2
