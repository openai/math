module

public import OAI.Analysis.Langlands.SchwartzConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Completeness of Schwartz space and pointwise limit criterion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff BoundedContinuousFunction

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance schwartz_continuousEval : ContinuousEval 𝓢(E, F) E F :=
  ContinuousEval.of_continuous_forget (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E F).continuous

private lemma jet_sub (f g : 𝓢(E, F)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (f - g : 𝓢(E, F)) x =
    iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x :=
  congrFun (iteratedFDeriv_sub (i := n) (f.smooth n) (g.smooth n)) x

private lemma smooth_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → 𝓢(E, F)} {j : (n : ℕ) → E → E [×n]→L[ℝ] F}
    (hj : ∀ n, TendstoUniformly (fun i ↦ iteratedFDeriv ℝ n (f i)) (j n) l) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ n, iteratedFDeriv ℝ n g = j n := by
  let e := fun n ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) F
  -- Uniform convergence identifies the successive jet derivatives.
  have hd (n : ℕ) (x : E) :
      HasFDerivAt (j n) (e n (j (n+1) x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      ((e n).isometry.uniformContinuous.comp_tendstoUniformly
        (hj (n+1))) ?_ (hj n).tendsto_at x
    intro i y
    unfold e
    rw [← fderiv_iteratedFDeriv]
    exact ((f i).smooth'.differentiable_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) y).hasFDerivAt
  let g := (continuousMultilinearCurryFin0 ℝ E F) ∘ j 0
  have he (n : ℕ) : iteratedFDeriv ℝ n g = j n := by
    induction n with
    | zero => ext; simp [iteratedFDeriv_zero_eq_comp, g]
    | succ n ih =>
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, (hd n x).fderiv,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨g, ?_, he⟩
  have hdiff (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n g) := by
    rw [he]
    exact fun x ↦ (hd n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ ↦ (hdiff n).continuous, fun n _ ↦ hdiff n⟩

variable [CompleteSpace F]

/-- Uniform weighted jet limits exist for any Cauchy filter. -/
private lemma jet_limits {l : Filter 𝓢(E, F)} (hl : Cauchy l) :
    ∃ j : (n : ℕ) → E → E [×n]→L[ℝ] F, ∀ k n : ℕ, ∀ ε > 0, ∀ᶠ (f : 𝓢(E, F)) in l, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x - j n x‖ ≤ ε := by
  rw [IsUniformAddGroup.cauchy_iff_tendsto, (schwartz_withSeminorms ℝ ..).tendsto_nhds] at hl
  have hc (k n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ p in l ×ˢ l, ∀ x, ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n p.1 x - iteratedFDeriv ℝ n p.2 x‖ < ε := by
    filter_upwards [hl.2 (k, n) ε hε] with p hp x
    rw [sub_zero] at hp
    rw [← jet_sub]
    exact ((p.1 - p.2).le_seminorm ℝ k n x).trans_lt hp
  have hp (n : ℕ) (x : E) : ∃ y, Tendsto (fun f : 𝓢(E, F) ↦ iteratedFDeriv ℝ n f x) l (𝓝 y) := by
    apply CompleteSpace.complete
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto, Metric.tendsto_nhds]
    refine ⟨hl.1, fun ε hε ↦ ?_⟩
    filter_upwards [hc 0 n ε hε] with p hp
    simpa using hp x
  choose j hj using hp
  refine ⟨j, fun k n ε hε ↦ ?_⟩
  have := hl.1
  filter_upwards [(hc k n ε hε).curry] with f hf x
  exact le_of_tendsto
    (((tendsto_const_nhds.sub (hj n x)).norm).const_mul _)
    (hf.mono fun g hg ↦ (hg x).le)

instance schwartz_completeSpace : CompleteSpace 𝓢(E, F) where
  complete {l} hl := by
    have := hl.1
    obtain ⟨j, hj⟩ := jet_limits hl
    have hu (n : ℕ) : TendstoUniformly
        (fun f : 𝓢(E, F) ↦ iteratedFDeriv ℝ n f) (j n) l := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hj 0 n (ε/2) (half_pos hε)] with f hf x
      rw [dist_comm, dist_eq_norm]
      exact (by simpa using hf x : _ ≤ ε/2).trans_lt (half_lt_self hε)
    obtain ⟨g, hg, he⟩ := smooth_limit hu
    let g' : 𝓢(E, F) := ⟨g, hg, fun k n ↦ by
      obtain ⟨f, hf⟩ := (hj k n 1 zero_lt_one).exists
      use SchwartzMap.seminorm ℝ k n f + 1
      intro x
      rw [he]
      calc
        _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ n f x‖ +
            ‖iteratedFDeriv ℝ n f x - j n x‖) := by
              gcongr
              simpa using norm_sub_le (iteratedFDeriv ℝ n f x)
                (iteratedFDeriv ℝ n f x - j n x)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (f.le_seminorm ℝ k n x) (hf x)⟩
    use g'
    rw [← tendsto_id', (schwartz_withSeminorms ℝ ..).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    filter_upwards [hj k n (ε/2) (half_pos hε)] with f hf
    refine (SchwartzMap.seminorm_le_bound ℝ k n (f - g') (half_pos hε).le
      (fun x ↦ ?_)).trans_lt (half_lt_self hε)
    rw [jet_sub, show iteratedFDeriv ℝ n g' = j n from he n]
    exact hf x

/-- Pointwise limits of bounded Schwartz families are Schwartz, with
convergence in Schwartz space. -/
theorem exists_tendsto_schwartz [FiniteDimensional ℝ E]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → 𝓢(E, F)} {g : E → F}
    (hb : ∀ k n, ∃ C, ∀ᶠ i in l, SchwartzMap.seminorm ℝ k n (f i) ≤ C)
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    ∃ g' : 𝓢(E, F), ⇑g' = g ∧ Tendsto f l (𝓝 g') := by
  have hc : Cauchy (map f l) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, tendsto_zero_schwartz ?_ ?_⟩
    · intro k n
      obtain ⟨C, hC⟩ := hb k n
      refine ⟨C + C, ((tendsto_fst.eventually hC).and (tendsto_snd.eventually hC)).mono ?_⟩
      rintro p ⟨h₁, h₂⟩
      exact (map_sub_le_add ..).trans (add_le_add h₁ h₂)
    · intro x
      simpa using! ((h x).comp tendsto_fst).sub ((h x).comp tendsto_snd)
  obtain ⟨g', hg⟩ := CompleteSpace.complete hc
  exact ⟨g', funext fun x ↦ tendsto_nhds_unique
    (((continuous_eval_const x).tendsto g').comp hg) (h x), hg⟩

end OAI.Analysis.Langlands
