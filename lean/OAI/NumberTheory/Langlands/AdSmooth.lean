module

public import OAI.LieTheory.Langlands.SmoothDefs
public import OAI.NumberTheory.Langlands.LieAlg.AdL
import OAI.LieTheory.Langlands.Units
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smoothness of the adjoint and other finite-dimensional representations
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  {n : WithTop ℕ∞}

lemma isC_monoidHom {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (φ : G →ₜ* A) : IsC n φ := by
  let φ' : G →ₜ* Aˣ :=
    ⟨(Units.map φ.toMonoidHom).comp toUnits.toMonoidHom,
      (φ.continuous.units_map φ.toMonoidHom).comp toUnits_homeomorph.continuous⟩
  exact isC_val.comp_hom φ'

namespace LieAlg

lemma isC_AdL : IsC n (AdL (G := G)) :=
  isC_monoidHom
    { toFun := AdL
      map_one' := ContinuousLinearMap.ext (fun X => Ad_one X)
      map_mul' := fun g h => ContinuousLinearMap.ext (fun X => Ad_mul g h X)
      continuous_toFun := continuous_AdL }

lemma isC_Ad (X : LieAlg G) : IsC n (fun g => Ad g X) :=
  isC_AdL.postcomp ((ContinuousLinearMap.apply ℝ (LieAlg G)) X).contDiff

end LieAlg
end OAI.NumberTheory.Langlands
