module

public import OAI.NumberTheory.Langlands.TailTensorBasic
public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.CategoryTheory.Langlands.ProfileTensor.ProfileTensor

/-! # Profile tensor for scalar local models -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [Subsingleton (Eval C)]

theorem evlen_eq_scalar (e : Eval C) : evlen e = len C := Length.ext fun X => by
  rw [← integral_evlen]
  have h : (fun z ↦ evlen z X) = fun _ ↦ evlen e X :=
    funext fun _ ↦ congrArg (fun z ↦ evlen z X) (Subsingleton.elim _ _)
  rw [h]
  simp

instance (priority := low) [SemTensor C] [TailTensor C] : ProfileTensor C where
  tau_tensor := tau_tensor
  profile_tensor X Y t := by
    obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (evalLaw C)
    rw [← evlen_eq_scalar e, profile_tensor]

end OAI.CategoryTheory.Langlands
