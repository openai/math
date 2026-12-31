module

public import OAI.NumberTheory.Langlands.LocalInduction
public import OAI.NumberTheory.Langlands.FinPlace.RelativeDifferent

/-!
# Relative discriminant exponent via global different
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem FinPlace.relDiscrExp_eq (v : FinPlace F) (f : F →+* E) :
    letI := f.toAlgebra
    v.relDiscrExp f = ∑ w ∈ v.over f, resDegree v.Comp w.Comp *
      multiplicity w.asIdeal (differentIdeal (𝓞 F) (𝓞 E)) := by
  let := f.toAlgebra
  unfold relDiscrExp
  apply Finset.sum_congr rfl
  intro w hw
  rw [multiplicity_rel_different]
  congr 1
  exact (congrArg (fun u : FinPlace F => diffExp u.Comp w.Comp)
    ((w.mem_over _ _).mp hw)).symm

end OAI.NumberTheory.Langlands
