module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadModelImpl

/-!
# Good models after shrinking
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common


open scoped nonZeroDivisors

/-- After shrinking the base one can find a smooth separated finite type
model with geometrically connected fibers; proper if the generic fiber is. -/
lemma GS.exists_model_away (R K : Type) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CharZero K]
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected] :
    ∃ a : R, ∃ ha : a ∈ R⁰, ∃ H : GS (Localization.Away a),
      H.FiniteType ∧ H.IsSmooth ∧ H.GeomConnected ∧ H.Separated ∧
      (IsProper G.scheme.hom → IsProper H.scheme.hom) ∧
      Nonempty (H.bc (RingNet.locι K R⁰ a ha) ≅ G) := by
  exact GS.exists_model_away_impl R K G

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
