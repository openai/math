module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Frozen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Sleet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop



open P3.Stars

variable {C : Context} {ι J : Type} {u : ι → ℝ}

variable {D : ι → Backdrop C} {B : ι → Plate} {s : ι → Scene}
variable (d : Frozen u D) (Y : Primary) (b : Plate.Frozen C u B)
    (g : Ribbon.Geo 0 (fun i => (D i).ribbon (s i)))
include d b g

theorem Frozen.showCell_any (t : ∀ i, Thick Y.height (s i) (B i)) :
    (hard C).GoodMap u (fun i => (D i).showCell Y (t i)) := by
  exact showCell_any_impl d Y b g t

theorem Frozen.skim_any (t : ∀ i, Gen (s i) (B i)) :
    (hard C).GoodMap u (fun i => (D i).skim Y (t i)) := by
  exact skim_any_impl d Y b g t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
