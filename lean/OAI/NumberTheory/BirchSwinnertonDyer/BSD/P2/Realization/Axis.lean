module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

/-- Action on the distinguished axes. -/
def axis (R : Realization) : R.Γ →* Equiv.Perm ℝ where
  toFun g := g none
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem axis_apply (R : Realization) (g : R.Γ) : R.axis g = g none := rfl

theorem axis_surjective (R : Realization) : Function.Surjective R.axis :=
  fun σ => ⟨(fun _ => σ),rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
