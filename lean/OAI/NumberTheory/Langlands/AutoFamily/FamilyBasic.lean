module

public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.NumberTheory.Langlands.SatakeDefs

/-! Basic notions for families. -/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.AutoFamily

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutoFamily F n)

def SphericalAE : Prop :=
  ∀ᶠ v in cofinite, (π (.finite v)).Spherical

noncomputable def dual : AutoFamily F n := fun v => (π v).dual

@[simp] lemma dual_apply (v : Place F) : π.dual v = (π v).dual := rfl

end OAI.NumberTheory.Langlands.AutoFamily
