module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
public section
namespace BSD.Probe.Stone.Privacy
open RAb

universe u

variable {P : Probe.{u}} {B : P.Stone} {q : B.Privacy} {M : Type u} [AddCommGroup M]

/-- Entropy of a part of label classes: supremum price over labels in the part. -/
theorem h_amount (X : (q.W M).Part) :
    h X ⊥ = q.amount (fun _ x => X (q.cls x)) := by
  have stable : ∀ ⦃U V⦄ (a : V ⟶ U) ⦃x⦄, X (q.cls x) → X (q.cls (B.pull a x)) :=
    fun _ _ a _ hx => by simpa using X.res a hx
  have e : q.classes (fun _ x => X (q.cls x)) = X :=
    le_antisymm (q.classes_le (fun _ _ hx => hx))
      (part_le_of_cls (fun _ _ hx => q.cls_classes stable hx))
  rw [← q.h_classes stable,e]

end BSD.Probe.Stone.Privacy

end
end OAI.NumberTheory.BirchSwinnertonDyer
