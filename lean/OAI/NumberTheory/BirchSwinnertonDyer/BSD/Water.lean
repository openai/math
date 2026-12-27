module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour

/-!
# Push up the Garden tower

For a map from the modular curve tending to the marked point.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

theorem foot_zero_id (D : ℕ) [Tall D] : foot D 0 = 𝟙 _ := by
  calc
    _ = foot D 0 ≫ foot D 0 := (linear_foot (t := 0) (s := 0) 0 0).symm
    _ = _ := sectionOf_foot (s := 0) 0

end BSD.P6.Esis.Garden

namespace BSD.Plate.Scene.Feeds
open P6.Esis.Garden

variable {r : ℚ →+* ℂ} {D : ℕ} [Tall D] {E : QP ℚ} {e : E.space.pt r}
  {f : vine D 0 ⟶ E}

/-- Push from the higher variety via its projection to the curve. -/
theorem pre_foot
    (h : ((vine D 0).scene r).Feeds (E.scene r) 0 e (f.pt r)) (t : ℕ) :
    ((vine D t).scene r).Feeds (E.scene r) t e ((foot D t ≫ f).pt r) :=
  h.pre _ _ (dim_vine D t).cdim (proper_foot D t r)

theorem pre_foot_zero_pour
    (h : ((vine D 0).scene r).Feeds (E.scene r) 0 e (f.pt r))
    (M : Type) [AddCommGroup M] :
    (h.pre_foot 0).pour M = h.pour M := by
  suffices ∀ (g : vine D 0 ⟶ E), g = f →
      ∀ hg : ((vine D 0).scene r).Feeds (E.scene r) 0 e (g.pt r),
      hg.pour M = h.pour M from
    this (foot D 0 ≫ f) (by rw [foot_zero_id, Category.id_comp]) _
  rintro _ rfl _
  rfl

end BSD.Plate.Scene.Feeds

end OAI.NumberTheory.BirchSwinnertonDyer
