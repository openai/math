module

public import OAI.NumberTheory.Langlands.CFT.CohomologyBasic

/-! Specialized maps on cohomology. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A : Type} [Group G] [CommGroup A] (ρ : Act G A)
  {G' A' : Type} [Group G'] [CommGroup A'] (ρ' : Act G' A')

theorem H2.map_congr {f f' : G' →* G} (hf : ∀ g, f g = f' g)
    {i i' : A →* A'} (hi : ∀ a, i a = i' a) (he he') :
    map ρ ρ' f i he = map ρ ρ' f' i' he' := by
  obtain rfl := MonoidHom.ext hf
  obtain rfl := MonoidHom.ext hi
  rfl

/-- Pullback (in particular, restriction). -/
def H2.pull (f : G' →* G) : H2 ρ →* H2 (ρ.comp f) :=
  map ρ (ρ.comp f) f (.id _) (fun _ _ => rfl)

end OAI.NumberTheory.Langlands.CFT
