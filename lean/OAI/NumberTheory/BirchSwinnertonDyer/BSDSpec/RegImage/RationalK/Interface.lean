module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Chains
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Stable.Model

/-!
Projection theorem.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

universe u

theorem RationalK.model (R : Type) [CommRing R] [Algebra ℚ R] {d : ℕ}
    (hd : 0 < d) (m : ℕ) :
    ∃ M : RationalK R d, Nonempty (Projection.{u} M m) :=
  ⟨_, Stable.projection hd m⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
