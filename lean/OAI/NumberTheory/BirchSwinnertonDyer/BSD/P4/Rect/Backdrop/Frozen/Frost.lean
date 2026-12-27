module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Hoarfrost

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pall

/-!
# Strong prices of frozen rectangle operations

Complements `Hoarfrost` by the price for extension by zero.
See [Shiver](Shiver.lean) for the general crossing prices.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen
variable {C : Context} {ι : Type} {u : ι → ℝ}
variable {D : ι → Backdrop C} (d : Frozen u D) (Y : Primary) {A B : ι → Plate}
include d

theorem inset (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (le : ∀ i, A i ≤ B i) (eq : ∀ i, (A i).face = (B i).face) :
    (hard C).GoodMap u (fun i ↦ (D i).inset Y (le i) (eq i)) := by
  exact d.inset_impl Y a b le eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen
