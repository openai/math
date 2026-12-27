module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion

/-!
## Primary systems

Starting with the low systems (minuscule effective systems Gaussian
isomorphic to a split 1-motive), allow stickers and stamped extensions,
with closure under sums and isomorphisms. Even though the new extensions
allow higher-weight unipotent path Galois periods,
this class is still countable.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff.PrimImpl

inductive IsPrimary : Coeff → Prop
  | low {A} : A.IsLow → IsPrimary A
  | sticker {A} : A.Sticker → HighOn → IsPrimary A
  | stamp {A B C} {i : A ⟶ B} {p : B ⟶ C} : Stamp i p → IsPrimary A → IsPrimary B
  | sum {A B} : IsPrimary A → IsPrimary B → IsPrimary (A.sum B)
  | iso {A B} : IsPrimary A → (A ≅ B) → IsPrimary B

lemma IsPrimary.sound {A} (h : IsPrimary A) : A.Sound := by
  induction h with
  | low h => exact h.sound
  | sticker h => exact h.sound
  | stamp h => exact h.sound
  | sum _ _ i j => exact i.sum j
  | iso _ e i => exact i.of_iso e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimImpl
