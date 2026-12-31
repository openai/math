module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite linear sampling

Finite-dimensional reconstruction when a family of linear maps separates.
Used e.g. for harmonic jets and (in Paper V) for orbit recovery.
-/

namespace OAI.Analysis.Harmonic.SolidHarmonic

/-- Linear reconstruction via finitely many tests. -/
public theorem finite_tests {A E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : A → E →L[ℝ] F) (h : ∀ x, (∀ a, T a x = 0) → x = 0) :
    ∃ (s : Finset A) (L : (s → F) →L[ℝ] E), ∀ x, L (fun a => T a x) = x := by
  classical
  let f (s : Finset A) : E →ₗ[ℝ] (s → F) := LinearMap.pi fun a => T a
  have : WellFoundedLT (Submodule ℝ E) := Submodule.finrank_strictMono.wellFoundedLT
  obtain ⟨s, -, least⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun s => (f s).ker) ⟨∅, trivial⟩
  have z : (f s).ker = ⊥ := by
    refine le_bot_iff.mp (fun x hx => show x = 0 from h x fun a => ?_)
    have sub : (f (insert a s)).ker ≤ (f s).ker :=
      fun _ hy => funext fun b => congrFun hy ⟨b, Finset.mem_insert_of_mem b.property⟩
    exact congrFun (least trivial sub hx) ⟨a, Finset.mem_insert_self ..⟩
  obtain ⟨L, hL⟩ := (f s).exists_leftInverse_of_injective z
  exact ⟨s, L.toContinuousLinearMap, DFunLike.congr_fun hL⟩

end OAI.Analysis.Harmonic.SolidHarmonic
