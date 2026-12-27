module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Ember

/-!
# Raw sections from rectangle sections
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw.Sheet

variable {C : P4.Context}

/-- Supply from wiring; at a valid star, given by rectangle sections
mapping to regular sections of the slot. -/
noncomputable def seed (D : Sheet C) (a : Spokes) :
    FAb.incl ⋙ D.W ⟶ D.view (.mero ∅) a := by
  exact D.fire a

@[reassoc] lemma seed_change {D E : Sheet C} {a b : Spokes} (h : Pass D E a b) :
    D.seed a ≫ h.change (.mero ∅) (h.nodeReady (.glob ∅)) =
    Functor.whiskerLeft _ (inc h.sheet) ≫ E.seed b := by
  exact fire_change h

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
