module

public import OAI.NumberTheory.Langlands.BlochKato.SR.TailHull
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Reading out coordinates

Extend a family of isometric collective readouts to the complete score space.
How to read the fixed projection.
The half-period pitch cancellation in alternating_fixed (also used
at call site) is inspired by `OAI.Analysis.Langlands.Age.Score.Atoms.Center`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Analysis.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)
  {I : Type} {F : I → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

theorem readouts (L : ∀ i, Age R.G →ₗ[ℝ] F i)
    (h : ∀ f, HasSum (fun i ↦ ‖L i f‖ ^ 2) (‖R.M.vec f‖ ^ 2)) :
    ∃ D : R.M.Space →ₗᵢ[ℝ] lp F 2, ∀ f i, D (R.M.vec f) i = L i f := by
  let V : Age R.G →ₗ[ℝ] lp F 2 := {
    toFun f := ⟨fun i ↦ L i f, memℓp_gen (by simpa using (h f).summable)⟩
    map_add' f g := by ext i; exact map_add (L i) f g
    map_smul' a f := by ext i; exact map_smul (L i) a f }
  have e (f) : ‖V f‖ = ‖R.M.vec f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (h f).tsum_eq]
    simpa [V] using lp.norm_rpow_eq_tsum (by norm_num) (V f)
  have b (f) : ‖V f‖ ≤ 1 * ‖R.M.vec f‖ := by rw [one_mul, e]
  let D := V.extendOfNorm R.M.vec
  have r (f) : D (R.M.vec f) = V f := LinearMap.extendOfNorm_eq R.valid.dense ⟨_, b⟩ f
  have n (x) : ‖D x‖ = ‖x‖ := by
    refine R.valid.dense.induction_on x (isClosed_eq D.continuous.norm continuous_norm) ?_
    intro f
    rw [r, e]
  refine ⟨⟨D.toLinearMap, n⟩, ?_⟩
  intro f i
  exact congrArg (lp.evalCLM ℝ F 2 i) (r f)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (k : R.M.Space →L[ℝ] E)

theorem steady_fixed (f : Age R.G) (a : E)
    (h : ∀ t, k (R.M.vec (f.slide t)) = a) :
    k (R.M.fixed.starProjection (R.M.vec f)) = a := by
  exact fixedProjection_tail
    ((convex_singleton a).linear_preimage k.toLinearMap)
    (isClosed_singleton.preimage k.continuous)
    (Filter.Eventually.of_forall h)

theorem alternating_fixed (s : ℝ)
    (h : ∀ f : Age R.G, k (R.M.vec (f.slide s)) = -k (R.M.vec f)) (f) :
    k (R.M.fixed.starProjection (R.M.vec f)) = 0 := by
  have e : R.M.fixed.starProjection (R.M.vec (f.slide s)) =
      R.M.fixed.starProjection (R.M.vec f) := by
    rw [← sub_eq_zero, ← map_sub,
      Submodule.starProjection_apply_eq_zero_iff]
    intro y hy
    rw [inner_sub_right, hy f s, sub_self]
  have kill (t) : k (R.M.vec ((f + f.slide s).slide t)) = 0 := by
    have a : (f + f.slide s).slide t = f.slide t + (f.slide s).slide t :=
      map_add (R.slideMap t) ..
    rw [a, slide_add, add_comm s, ← slide_add, map_add, map_add, h, add_neg_cancel]
  have d := R.steady_fixed k _ 0 kill
  rw [map_add, map_add, map_add, e, ← two_smul ℝ] at d
  exact (smul_eq_zero.mp d).resolve_left two_ne_zero

end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
