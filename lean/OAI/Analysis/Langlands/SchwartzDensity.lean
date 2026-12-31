module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.Analysis.Langlands.SchwartzAffine
public import OAI.Analysis.Langlands.TestSchwartz

/-!
# Cutoff approximation in Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

open Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open TopologicalSpace
open scoped Distributions

variable [FiniteDimensional ℝ E]

/-- Standard smooth cutoff: 1 on the closed unit ball, supported within radius 2. -/
def cutoffBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Cutoff dilated by `n+1`. -/
def schwartzCutoff (n : ℕ) (x : E) : ℝ :=
  cutoffBump E (((n : ℝ) + 1)⁻¹ • x)

lemma schwartzCutoff_nonneg (n : ℕ) (x : E) : 0 ≤ schwartzCutoff n x :=
  (cutoffBump E).nonneg

lemma schwartzCutoff_le_one (n : ℕ) (x : E) : schwartzCutoff n x ≤ 1 :=
  (cutoffBump E).le_one

lemma schwartzCutoff_eq_one (n : ℕ) (x : E) (hx : ‖x‖ ≤ n + 1) :
    schwartzCutoff n x = 1 := by
  apply (cutoffBump E).one_of_mem_closedBall
  rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    show (cutoffBump E).rIn = 1 from rfl, inv_mul_le_iff₀ (by positivity), mul_one]

lemma schwartzCutoff_eventually (x : E) : ∀ᶠ n in atTop, schwartzCutoff n x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)]
    with n hn using schwartzCutoff_eq_one n x (le_trans hn (le_add_of_nonneg_right zero_le_one))

lemma schwartzCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (schwartzCutoff (E := E) n) :=
  (cutoffBump E).contDiff.comp (contDiff_const.smul contDiff_id)

lemma schwartzCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (schwartzCutoff (E := E) n) :=
  (cutoffBump E).hasCompactSupport.comp_homeomorph
    (Units.mk0 (((n : ℝ) + 1)⁻¹) (by positivity) •
      ContinuousLinearEquiv.refl ℝ E).toHomeomorph

lemma schwartzCutoff_jetGrowth (N : ℕ) :
    ∃ C, ∀ n : ℕ, JetGrowth (schwartzCutoff (E := E) n) N 0 C := by
  let f : 𝓢(E, ℝ) :=
    (cutoffBump E).hasCompactSupport.toSchwartzMap (cutoffBump E).contDiff
  use schwartzBound N f
  intro n m hm x
  let L : E →L[ℝ] E := (((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    change ‖(((n : ℝ) + 1)⁻¹) • x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by simp)) (norm_nonneg _)
  refine (norm_jet_comp_clm (f.smooth ⊤) L m x).trans ?_
  simp only [pow_zero]
  exact mul_le_mul (by simpa using jetGrowth_schwartz f N m hm (L x))
    (pow_le_one₀ (norm_nonneg _) hL) (by positivity) (apply_nonneg ..)

/-- Cutoff of a Schwartz function as a test function. -/
def cutoffTest (n : ℕ) (f : 𝓢(E, F)) : 𝓓((⊤ : Opens E), F) where
  toFun x := schwartzCutoff n x • f x
  contDiff' := (schwartzCutoff_contDiff n).smul (f.smooth ⊤)
  hasCompactSupport' := (schwartzCutoff_hasCompactSupport n).smul_right
  tsupport_subset' := Set.subset_univ _

@[simp] lemma cutoffTest_apply (n : ℕ) (f : 𝓢(E, F)) (x : E) :
    cutoffTest n f x = schwartzCutoff n x • f x := rfl

lemma tendsto_cutoffTest (f : 𝓢(E, F)) :
    Tendsto (fun n ↦ (cutoffTest n f).toSchwartzMap) atTop (𝓝 f) := by
  refine tendsto_schwartz_bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (g := schwartzCutoff) (g₀ := fun _ ↦ 1)
    (fun x ↦ tendsto_const_nhds.congr' ((schwartzCutoff_eventually x).mono fun _ h ↦ h.symm))
    (Eventually.of_forall schwartzCutoff_contDiff) ?_
    (tendsto_const_nhds (x := f)) (Eventually.of_forall fun _ _ ↦ rfl)
    (fun x ↦ (one_smul ℝ (f x)).symm)
  intro N
  obtain ⟨C, hC⟩ := schwartzCutoff_jetGrowth (E := E) N
  exact ⟨_, _, Eventually.of_forall hC⟩

/-- Test functions are dense in Schwartz space. -/
theorem _root_.OAI.Analysis.Langlands.TestFunction.denseRange_toSchwartzMap :
    DenseRange (TestFunction.toSchwartzMap : 𝓓((⊤ : Opens E), F) → 𝓢(E, F)) :=
  fun f ↦ mem_closure_of_tendsto (tendsto_cutoffTest f)
    (Eventually.of_forall fun n ↦ ⟨cutoffTest n f, rfl⟩)

lemma dense_hasCompactSupport : Dense {f : 𝓢(E, F) | HasCompactSupport (⇑f)} :=
  Dense.mono (by
    rintro _ ⟨f, rfl⟩
    exact f.hasCompactSupport) TestFunction.denseRange_toSchwartzMap

end OAI.Analysis.Langlands
