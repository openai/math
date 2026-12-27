module
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp

/-- The local fields needed here are ℂ and nonarchimedean fields. -/
class RegularField (K : Type*) [NormedField K] : Prop where
  either : IsUltrametricDist K ∨ ∃ σ : K →+* ℂ, ∀ z, ‖σ z‖ = ‖z‖

instance : RegularField ℂ := ⟨.inr ⟨.id ℂ,fun _ => rfl⟩⟩

instance (K : Type*) [NormedField K] [IsUltrametricDist K] : RegularField K :=
  ⟨.inl inferInstance⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
