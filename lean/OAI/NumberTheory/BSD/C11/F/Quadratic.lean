module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option autoImplicit false

@[expose] public section
namespace OAI.NumberTheory.BSD.C11

noncomputable section

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

scoped instance : FiniteDimensional ℝ (QuadraticMap ℝ E F) :=
  FiniteDimensional.of_injective QuadraticMap.associated (QuadraticMap.associated_rightInverse ℝ).injective

scoped instance : NormedAddCommGroup (QuadraticMap ℝ E F) :=
  NormedAddCommGroup.induced _ _ (Module.finBasis ℝ _).equivFun (Module.finBasis ℝ _).equivFun.injective

scoped instance : NormedSpace ℝ (QuadraticMap ℝ E F) :=
  NormedSpace.induced _ _ _ (Module.finBasis ℝ _).equivFun

scoped instance : MeasurableSpace (QuadraticMap ℝ E F) := borel _

scoped instance : BorelSpace (QuadraticMap ℝ E F) := ⟨rfl⟩

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

theorem _root_.Continuous.quad_assoc {q : X → QuadraticMap ℝ E F} {u v : X → E}
    (hq : Continuous q) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => (q x).associated (u x) (v x) := by
  let f : (E →ₗ[ℝ] F) →ₗ[ℝ] (E →L[ℝ] F) := LinearMap.toContinuousLinearMap.toLinearMap
  let g : QuadraticMap ℝ E F →ₗ[ℝ] E →L[ℝ] E →L[ℝ] F :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((f.compRight ℝ).comp QuadraticMap.associated)
  have h : Continuous (fun x => g (q x)) := g.continuous_of_finiteDimensional.comp hq
  exact (h.clm_apply hu).clm_apply hv

theorem _root_.Continuous.quad_app {q : X → QuadraticMap ℝ E F} {u : X → E}
    (hq : Continuous q) (hu : Continuous u) : Continuous fun x => q x (u x) := by
  exact (hq.quad_assoc hu hu).congr fun x => QuadraticMap.associated_eq_self_apply ℝ _ _

end
end
end OAI.NumberTheory.BSD.C11
