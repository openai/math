module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp

-- internal

/-!
# Local physical representatives of periodic distributions

Compare against periodized compactly supported tests. Used with
representatives square-integrable on the domain.

`RepIn` is the interface relating Fourier data with physical-space
fields and weak derivatives (`repIn_dp_iff`). Think of `u` satisfying
`Slow u` (periodic distribution); we don't always need to assume this
because `pair` is total and has some unconditional identities. Then
physical representatives on any domain are unique (`RepIn.unique`),
and having a common representative on the domain implies agreement
as distributions there (`EqIn`). Here as usual these functions are
defined globally, but only a.e. values on the interior matter.

Examples:
* global L² data `u`: represented everywhere by `reprD u`
* L² field on a domain in a fundamental cube: locally represents
  the coefficients `fcIn` of its zero-extension.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

variable {d n : ℕ} {s : Set (X d)} {u v : D d} {f g : X d → ℂ}

/-- `u` is represented on the interior by `f`. -/
@[expose] def RepIn (u : D d) (f : X d → ℂ) (s : Set (X d)) : Prop :=
  ∀ φ : X d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior s →
    pair u (fc (roll φ)) = cvol d • ∫ x, φ x * f x

/-- Coefficients by zero-extension (for domains in a fundamental cube). -/
@[expose] def fcIn (s : Set (X d)) (f : X d → ℂ) : D d :=
  fc ((interior s).indicator f)

lemma RepIn.mono (h : RepIn u f s) {t : Set (X d)} (ht : t ⊆ s) : RepIn u f t := /-impl-/ by
  exact fun φ hφ hc hs => h _ hφ hc (hs.trans (interior_mono ht))

lemma RepIn.congr (h : RepIn u f s) (he : f =ᵐ[volIn s] g) : RepIn u g s := /-impl-/ by
  intro φ hφ hc hs
  rw [h _ hφ hc hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp he] with x hx
  by_cases hx' : φ x = 0
  · rw [hx', zero_mul, zero_mul]
  · rw [hx (hs (subset_tsupport _ hx'))]

-- begin internal

private lemma cast_test {ψ : X d → ℝ} (h : WTest s ψ) :
    ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) ∧ HasCompactSupport (Complex.ofRealCLM ∘ ψ) ∧
    tsupport (Complex.ofRealCLM ∘ ψ) ⊆ interior s :=
  ⟨Complex.ofRealCLM.contDiff.comp h.smooth, h.compact.comp_left (map_zero _),
    (tsupport_comp_subset (map_zero _) _).trans h.supp⟩

-- end internal

lemma RepIn.unique (h : RepIn u f s) (h' : RepIn u g s)
    (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s)) :
    f =ᵐ[volIn s] g := /-impl-/ by
  apply ae_eq_of_wtest (locallyIntegrableOn_of_lp hf) (locallyIntegrableOn_of_lp hg)
  intro ψ t
  obtain ⟨a, b, c⟩ := cast_test t
  exact smul_right_injective _ (cvol_pos d).ne' ((h _ a b c).symm.trans (h' _ a b c))

lemma EqIn.repIn (he : EqIn u v s) (h : RepIn v f s) : RepIn u f s := /-impl-/ by
  intro φ a b c
  exact (eqIn_iff_roll.mp he φ a b c).trans (h φ a b c)

lemma RepIn.eqIn (h : RepIn u f s) (h' : RepIn v f s) :
    EqIn u v s := /-impl-/ by
  exact eqIn_iff_roll.mpr fun φ a b c => (h φ a b c).trans (h' φ a b c).symm

lemma repIn_dp_iff (h : RepIn u f s)
    (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s)) (i : Fin d) :
    RepIn (dp i u) g s ↔ IsWpd s i f g := /-impl-/ by
  have hpair (φ : X d → ℂ) (a : ContDiff ℝ ∞ φ) (b : HasCompactSupport φ)
      (c : tsupport φ ⊆ interior s) :
      pair (dp i u) (fc (roll φ)) = cvol d • -(∫ x, pd i φ x * f x) := by
    have hs : tsupport (pd i φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
    rw [pair_dp, ← (test_roll b a).fc_pd, pd_roll b (a.differentiable (by simp)),
      h (pd i φ) ((a.fderiv_right (by simp)).clm_apply contDiff_const)
        (b.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans c), smul_neg]
  constructor
  · intro he
    refine .of_wtest hg fun ψ t => ?_
    obtain ⟨a, b, c⟩ := cast_test t
    have eq := smul_right_injective _ (cvol_pos d).ne'
      ((he _ a b c).symm.trans (hpair _ a b c))
    have : pd i (Complex.ofRealCLM ∘ ψ) = Complex.ofRealCLM ∘ pd i ψ :=
      funext fun x => pd_clm i Complex.ofRealCLM (t.smooth.differentiable (by simp) x)
    rw [this] at eq
    exact eq
  · intro he φ a b c
    rw [hpair _ a b c]
    congr 1
    exact (he.test_bilinear (ContinuousLinearMap.mul ℝ ℂ)
      (locallyIntegrableOn_of_lp hf) (a.of_le (by simp)) b c).2.2.symm

lemma RepIn.dps (h : RepIn u f s) (hf : MemH n f s)
    {w : List (Fin d)} (hw : w.length ≤ n) :
    RepIn (Torus.dps w u) (wpds s w f) s := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i w ih =>
    have hw' : w.length < n := hw
    exact (repIn_dp_iff (ih hw'.le) (hf.lp_wpds hw'.le)
      (hf.lp_wpds hw) i).mpr (hf.deriv w hw' i)

lemma repIn_fc (hp : Per f) (hf : MemLp f 2 (μ d)) :
    RepIn (fc f) f s := /-impl-/ by
  intro φ a b _
  rw [pair_fc_roll hp (hf.integrable (by norm_num)) a b]
  simp_rw [mul_comm (f _)]

lemma repIn_reprD (hu : (tor d).Has 0 u) : RepIn u (reprD u) s := /-impl-/ by
  nth_rw 1 [← fc_reprD hu]
  exact repIn_fc (per_reprD _) (memLp_reprD u)

lemma eqIn_iff_ae (hu : (tor d).Has 0 u) (hv : (tor d).Has 0 v) :
    EqIn u v s ↔ reprD u =ᵐ[volIn s] reprD v := /-impl-/ by
  have h := eqIn_fc_per_iff (s := s) (per_reprD _) (integrable_reprD u)
    (per_reprD _) (integrable_reprD v)
  rwa [fc_reprD hu, fc_reprD hv,
    ← ae_restrict_iff' isOpen_interior.measurableSet] at h

lemma fcIn_congr (he : f =ᵐ[volIn s] g) : fcIn s f = fcIn s g := /-impl-/ by
  apply fc_congr
  apply Eventually.filter_mono (ae_mono ((μ_le_restrict d).trans Measure.restrict_le_self))
  exact (ae_eq_restrict_iff_indicator_ae_eq isOpen_interior.measurableSet).mp he

-- begin internal

private lemma lpCube (hf : MemLp f 2 (volIn s)) :
    MemLp ((interior s).indicator f) 2 (μ d) :=
  ((memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr hf).mono_measure
    ((μ_le_restrict d).trans Measure.restrict_le_self)

-- end internal

lemma bd_fcIn (hf : MemLp f 2 (volIn s)) :
    (tor d).Bd 0 (fcIn s f) (lpNorm f 2 (volIn s)) := /-impl-/ by
  rw [fcIn, bd_fc_iff (lpCube hf), ← norm2_eq_lpNorm hf.aestronglyMeasurable]
  change norm2 (μ d) ((interior s).indicator f) ≤ _
  rw [norm2_indicator isOpen_interior.measurableSet]
  exact norm2_mono_measure (Measure.restrict_mono subset_rfl
    ((μ_le_restrict d).trans Measure.restrict_le_self)) hf

lemma repIn_fcIn (hs : interior s ⊆ cube d) (hf : MemLp f 2 (volIn s)) :
    RepIn (fcIn s f) f s := /-impl-/ by
  intro φ a b c
  have hφ : Function.support φ ⊆ interior s := (subset_tsupport φ).trans c
  rw [fcIn, pair_fc_fc (lpCube hf) (memLp_μ (continuous_roll b a.continuous) 2),
    integral_μ, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 2
    ext1 x
    by_cases hx : x ∈ interior s
    · rw [indicator_of_mem hx, roll_eqOn_cube (hφ.trans hs) (hs hx), mul_comm]
    · rw [indicator_of_notMem hx, show φ x = 0 by by_contra h; exact hx (hφ h),
        zero_mul, zero_mul]
  · intro x hx
    rw [indicator_of_notMem (mt (@hs x) hx), zero_mul]

lemma fcIn_add (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s)) :
    fcIn s (f + g) = fcIn s f + fcIn s g := /-impl-/ by
  unfold fcIn
  rw [← fc_add ((lpCube hf).integrable (by norm_num)) ((lpCube hg).integrable (by norm_num))]
  exact congrArg fc (indicator_add _ f g)

lemma fcIn_smul (a : ℂ) : fcIn s (a • f) = a • fcIn s f := /-impl-/ by
  unfold fcIn
  rw [← fc_smul]
  exact congrArg fc (indicator_const_smul _ a f)

lemma conjD_fcIn :
    conjD (fcIn s f) = fcIn s (fun x => (starRingEnd ℂ) (f x)) := /-impl-/ by
  unfold fcIn
  rw [← fc_conj]
  exact congrArg fc (indicator_comp_of_zero (map_zero (starRingEnd ℂ))).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
