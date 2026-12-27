module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl

/-!
# Universality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

theorem exists_cart {X Y : Land} (f : Y ⟶ X) (B : Box Y) :
    ∃ (A : Box X) (e : pull f A ⟶ B), Cart f e := by
  exact Backend.exists_cart f B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
