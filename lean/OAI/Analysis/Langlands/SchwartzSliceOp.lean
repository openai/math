module

public import OAI.Analysis.Langlands.SchwartzSlice
import OAI.Analysis.Langlands.SchwartzCriterion
import OAI.Analysis.Langlands.SchwartzCurve
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Extension of a Schwartz-space operator to functions with additional variables
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {X E F V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [FiniteDimensional ℝ E]

open LineDeriv in
private lemma slice_deriv [CompleteSpace V] (T : 𝓢(E, V) →L[ℝ] 𝓢(F, W))
    (f : 𝓢(X × E, V)) (u : X) (x : X) (y : F) :
    HasLineDerivAt ℝ (fun z : X × F ↦ T (slice f z.1) z.2)
      (T (slice (∂_{(u, (0 : E))} f) x) y) (x, y) (u, 0) := by
  let g := ∂_{(u, (0 : E))} f
  have hd (a : E) (t : ℝ) : HasDerivAt (fun s ↦ slice f (x+s • u) a) (slice g (x+t • u) a) t := by
    have h : HasDerivAt (fun s ↦ f ((x, a) + s • (u, (0 : E)))) (g ((x, a) + t • (u, 0))) t :=
      hasDerivAt_of_hasLineDerivAt ((f.hasFDerivAt _).hasLineDerivAt _)
    simpa [Prod.smul_mk] using h
  have hc : Continuous (fun s : ℝ ↦ slice g (x+s • u)) := by fun_prop
  have hh : HasDerivAt (fun s ↦ T (slice f (x+s • u)) y) (T (slice g (x+(0 : ℝ)•u)) y) (0 : ℝ) :=
    hasDerivAt_schwartz_clm hd hc ((schwartzEval y).comp T) 0
  simpa [HasLineDerivAt, Prod.smul_mk, g] using hh

omit [FiniteDimensional ℝ E] in
private lemma slice_decay (T : 𝓢(E, V) →L[ℝ] 𝓢(F, W)) (k : ℕ) :
    ∃ N C, 0 < C ∧ ∀ (f : 𝓢(X × E, V)) (z : X × F),
      ‖z‖^k * ‖T (slice f z.1) z.2‖ ≤ C * schwartzBound N f := by
  obtain ⟨N, C, hC, h⟩ := continuous_seminorm_le_schwartzBound
    ((schwartzBound k (E := F) (F := W)).comp T.toLinearMap) ((continuous_schwartzBound k).comp T.continuous)
  change ∀ g, schwartzBound k (T g) ≤ _ at h
  refine ⟨k+N, C, hC, ?_⟩
  rintro f ⟨x, y⟩
  have hy (m : ℕ) (hm : m ≤ k) :
      ‖y‖^m * ‖T (slice f x) y‖ ≤ C * schwartzBound N (slice f x) := by
    refine le_trans ?_ (h _)
    refine le_trans ?_ (seminorm_le_schwartzBound hm (Nat.zero_le _) _)
    simpa using (T (slice f x)).le_seminorm ℝ m 0 y
  change (max ‖x‖ ‖y‖)^k * ‖T (slice f x) y‖ ≤ _
  rcases le_total ‖y‖ ‖x‖ with h'|h'
  · rw [max_eq_left h']
    have h0 := hy 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h0
    refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (schwartzBound_slice ..) hC.le
  · rw [max_eq_right h']
    refine (hy k le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h0 := schwartzBound_slice f x N 0
    rw [pow_zero, one_mul, zero_add] at h0
    exact h0.trans (schwartzBound_mono (Nat.le_add_left ..) _)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ X] [CompleteSpace V]

lemma exists_sliceOp (T : 𝓢(E, V) →L[ℝ] 𝓢(F, W)) :
    ∃ g : 𝓢(X × E, V) → 𝓢(X × F, W), Continuous g ∧
      ∀ f z, g f z = T (slice f z.1) z.2 := by
  let P (g : 𝓢(X × E, V) → X × F → W) :=
    ∃ (h : 𝓢(X × E, V) → 𝓢(X × E, V)) (S : 𝓢(E, V) →L[ℝ] 𝓢(F, W)),
      Continuous h ∧ g = fun f z ↦ S (slice (h f) z.1) z.2
  let b := Module.finBasis ℝ X
  let c := Module.finBasis ℝ F
  refine schwartz_criterion P (b.prod c) ?_ ?_ ?_ ?_ _ ⟨id, T, continuous_id, rfl⟩
  · rintro _ ⟨h, S, hc, rfl⟩ f
    exact (S.continuous.comp (continuous_slice continuous_const continuous_fst)).eval
      continuous_snd
  · rintro _ ⟨h, S, hc, rfl⟩ z
    exact (S.continuous.comp (continuous_slice hc continuous_const)).eval_const _
  · rintro _ ⟨h, S, hc, rfl⟩ (i|i) <;> simp only [Module.Basis.prod_apply,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    · let D := LineDeriv.lineDerivOpCLM ℝ 𝓢(X × E, V) (b i, (0 : E))
      exact ⟨_, ⟨D ∘ h, S, D.continuous.comp hc, rfl⟩, fun f z ↦
        slice_deriv S (h f) (b i) z.1 z.2⟩
    · let D := LineDeriv.lineDerivOpCLM ℝ 𝓢(F, W) (c i)
      refine ⟨_, ⟨h, D.comp S, hc, rfl⟩, ?_⟩
      intro f z
      simpa only [HasLineDerivAt, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero,
        add_zero] using! ((S (slice (h f) z.1)).hasFDerivAt z.2).hasLineDerivAt (c i)
  · rintro _ ⟨h, S, hc, rfl⟩ f k
    obtain ⟨N, C, hC, hd⟩ := slice_decay (X := X) S k
    obtain ⟨M, hM⟩ := schwartzBound_eventually_le (hc.tendsto f) N
    exact ⟨C*M, hM.mono fun f' hf z ↦
      (hd (h f') z).trans (mul_le_mul_of_nonneg_left hf hC.le)⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  [NormedSpace 𝕜 W] [IsScalarTower ℝ 𝕜 W]

/-- Apply a continuous linear operator slice by slice. -/
def sliceOp (T : 𝓢(E, V) →L[𝕜] 𝓢(F, W)) : 𝓢(X × E, V) →L[𝕜] 𝓢(X × F, W) := by
  let g := (exists_sliceOp (X := X) (T.restrictScalars ℝ)).choose
  have hc : Continuous g := (exists_sliceOp _).choose_spec.1
  have he (f : 𝓢(X × E, V)) : (fun z : X × F ↦ T (slice f z.1) z.2) = ⇑(g f) :=
    (funext ((exists_sliceOp (T.restrictScalars ℝ)).choose_spec.2 f)).symm
  refine
    { toFun := fun f ↦ ⟨fun z ↦ T (slice f z.1) z.2, ?_, ?_⟩
      map_add' := ?_
      map_smul' := ?_
      cont := ?_ }
  · rw [he]; exact (g f).smooth'
  · rw [he]; exact (g f).decay'
  · intro f f'
    ext z
    exact DFunLike.congr_fun (T.map_add (slice f z.1) (slice f' z.1)) z.2
  · intro c f
    ext z
    exact DFunLike.congr_fun (T.map_smul c (slice f z.1)) z.2
  · refine hc.congr fun f ↦ ?_
    ext z
    exact congrFun (he f).symm z

lemma sliceOp_apply (T : 𝓢(E, V) →L[𝕜] 𝓢(F, W)) (f : 𝓢(X × E, V)) (z : X × F) :
    sliceOp T f z = T (slice f z.1) z.2 := rfl

@[simp] lemma slice_sliceOp (T : 𝓢(E, V) →L[𝕜] 𝓢(F, W)) (f : 𝓢(X × E, V)) (x : X) :
    slice (sliceOp T f) x = T (slice f x) := rfl

end OAI.Analysis.Langlands
