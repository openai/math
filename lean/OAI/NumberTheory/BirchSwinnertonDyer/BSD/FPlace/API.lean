module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal

/-!
# Ramification under restriction to a normal subextension
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Places E]
    [Algebra K E] [IsGalois K E]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
    [Algebra E L] [IsScalarTower K E L]
    (w : FPlace L)

lemma image_frobCoset (n : ℤ) :
    AlgEquiv.restrictNormalHom E '' w.frobCoset K n =
      (w.below E).frobCoset K n := by
  exact image_frobCoset_aux K E w n

/-- Herbrand's theorem. -/
lemma map_upper (r : ℝ) :
    (w.upper K r).map (AlgEquiv.restrictNormalHom E) = (w.below E).upper K r := by
  exact map_upper_aux K E w r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace
