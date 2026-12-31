module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Consolidated Schwartz seminorms
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "p" => SchwartzMap.seminorm ℝ

/-- Consolidated seminorm of order `N`: maximum over the Schwartz seminorms
with both indices ≤ `N`. -/
def schwartzBound (N : ℕ) : Seminorm ℝ 𝓢(E, F) :=
  (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E F)

lemma seminorm_le_schwartzBound {k n N : ℕ} (hk : k ≤ N) (hn : n ≤ N) (f : 𝓢(E, F)) :
    p k n f ≤ schwartzBound N f :=
  Finset.le_sup (f := schwartzSeminormFamily ℝ E F) (b := (k,n))
    (Finset.mem_Iic.mpr (show (k,n) ≤ (N,N) from ⟨hk, hn⟩)) f

lemma schwartzBound_le {N : ℕ} {f : 𝓢(E, F)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ≤ N, ∀ n ≤ N, p k n f ≤ C) : schwartzBound N f ≤ C :=
  Seminorm.finset_sup_apply_le hC fun _ hi ↦ h _ (Finset.mem_Iic.mp hi).1 _ (Finset.mem_Iic.mp hi).2

lemma schwartzBound_le_of_bound {N : ℕ} {f : 𝓢(E, F)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ≤ N, ∀ n ≤ N, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    schwartzBound N f ≤ C :=
  schwartzBound_le hC fun _ hk _ hn ↦ SchwartzMap.seminorm_le_bound _ _ _ _ hC (h _ hk _ hn)

lemma schwartzBound_mono {N M : ℕ} (h : N ≤ M) (f : 𝓢(E, F)) :
    schwartzBound N f ≤ schwartzBound M f :=
  schwartzBound_le (apply_nonneg ..) fun _ hk _ hn ↦
    seminorm_le_schwartzBound (hk.trans h) (hn.trans h) f

lemma one_add_le_schwartzBound {k n N : ℕ} (hk : k ≤ N) (hn : n ≤ N) (f : 𝓢(E, F)) (x : E) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ 2 ^ N * schwartzBound N f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,N)) hk hn f x

theorem schwartzBound_withSeminorms : WithSeminorms (schwartzBound (E := E) (F := F)) := by
  apply (schwartz_withSeminorms ℝ ..).congr
  · intro N
    refine ⟨Finset.Iic (N,N), 1, ?_⟩
    rw [one_smul]
    rfl
  · rintro ⟨k, n⟩
    refine ⟨{max k n}, 1, ?_⟩
    rw [one_smul, Finset.sup_singleton]
    exact seminorm_le_schwartzBound (le_max_left k n) (le_max_right k n)

@[fun_prop] lemma continuous_schwartzBound (N : ℕ) :
    Continuous (schwartzBound N : 𝓢(E, F) → ℝ) :=
  schwartzBound_withSeminorms.continuous_seminorm N

lemma continuous_seminorm_le_schwartzBound (q : Seminorm ℝ 𝓢(E, F)) (hq : Continuous q) :
    ∃ N, ∃ C : ℝ, 0 < C ∧ ∀ f, q f ≤ C * schwartzBound N f := by
  obtain ⟨s, C, hC, h⟩ := q.bound_of_continuous schwartzBound_withSeminorms hq
  refine ⟨s.sup id, C, by positivity, fun f ↦ (h f).trans ?_⟩
  change ↑C * (s.sup schwartzBound) f ≤ _
  exact mul_le_mul_of_nonneg_left
    (Seminorm.finset_sup_apply_le (apply_nonneg ..) fun i hi ↦
      schwartzBound_mono (Finset.le_sup (f := id) hi) f) C.coe_nonneg

lemma clm_norm_le_schwartzBound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : 𝓢(E, F) →L[ℝ] G) :
    ∃ N, ∃ C : ℝ, 0 < C ∧ ∀ f, ‖L f‖ ≤ C * schwartzBound N f :=
  continuous_seminorm_le_schwartzBound
    ((normSeminorm ℝ G).comp L.toLinearMap) L.continuous.norm

end OAI.Analysis.Langlands
