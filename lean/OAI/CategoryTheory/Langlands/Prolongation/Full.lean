module

public import OAI.CategoryTheory.Langlands.ProlongationEmbedding
public import OAI.NumberTheory.Langlands.ELength
import OAI.NumberTheory.Langlands.AF.DensityFull

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Prolongation

open NumberTheory.Langlands

universe u
variable [Serre.Available.{u}] (C : Ac.{u}) [Abel C] [Measured C]

/-- The canonical extended length. -/
instance : EMeasured (Prolongation C) := ⟨length C, faithful C⟩

theorem elen_eq : elen (Prolongation C) = length C := rfl

variable [LengthComplete C]

theorem inc_sub_bijective {X : C} : Function.Bijective ((inc C).sub (X := X)) :=
  ⟨(inc_faithful C).sub_injective,inc_sub_surj⟩

/-- For subobject-complete categories, prolongation is a full extension. -/
theorem inc_full : (inc C).Full :=
  (inc_exact C).full_of_sub_bijective fun _ => inc_sub_bijective C

end OAI.CategoryTheory.Langlands.Prolongation
