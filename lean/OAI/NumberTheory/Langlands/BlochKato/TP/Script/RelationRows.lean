module
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# All relations on a tuple via finitely many
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

public theorem relation_rows {J : Type*} [Fintype J] (K : Type*) [Field K]
    {X : Type*} [AddCommGroup X] [Module K X] (x : J → X)
    (Y : Type*) [AddCommGroup Y] [Module K Y] :
    ∃ a : J → J → K, (∀ i, ∑ j, a i j • x j = 0) ∧
    ∀ y : J → Y, (∀ i, ∑ j, a i j • y j = 0) → ∃ f : X →ₗ[K] Y, ∀ j, f (x j) = y j := by
  classical
  let F := Fintype.linearCombination K x
  let e (i : J) (j : J) : K := if i = j then 1 else 0
  have he (i) : F (e i) = x i := by simp [F, e, Fintype.linearCombination_apply, ite_smul]
  obtain ⟨G, hG⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨g, hg⟩ := G.exists_extend
  have hg' (i) : F (g (x i)) = x i := by
    rw [← he]
    rw [← hg] at hG
    exact congrArg Subtype.val <|
      LinearMap.congr_fun hG (F.rangeRestrict (e i))
  refine ⟨fun i => g (x i) - e i, fun i => ?_, fun y hy => ?_⟩
  · rw [← Fintype.linearCombination_apply]
    change F _ = _
    rw [map_sub, he, hg', sub_self]
  · refine ⟨(Fintype.linearCombination K y).comp g, fun i => ?_⟩
    specialize hy i
    rw [← Fintype.linearCombination_apply, map_sub, sub_eq_zero] at hy
    rw [LinearMap.comp_apply, hy]
    simp [e, Fintype.linearCombination_apply, ite_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
