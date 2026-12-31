module

public import OAI.NumberTheory.Langlands.BlochKato.Grades

/-! # Axis convention: false = horizontal, true = vertical. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace DegreePair

variable {X : Type*} [PseudoMetricSpace X] (D : DegreePair X)

def side : Bool → Concave X
  | false => D.h
  | true => D.v

@[simp] theorem side_false : D.side false = D.h := rfl
@[simp] theorem side_true : D.side true = D.v := rfl

theorem mem_dom_iff_side (x : X) : x ∈ D.dom ↔ ∀ i, x ∈ (D.side i).dom := by
  simp [dom]

end DegreePair

namespace BlochKato.Grades

open EN

variable {K : LabelKit} {X : Geo K} (f : Grades X)

def side (i : Bool) : Family X := ⟨fun A => (f A).side i⟩

theorem side_obj (i A) : f.side i A = (f A).side i := rfl

@[simp] theorem side_false : f.side false = f.h := rfl
@[simp] theorem side_true : f.side true = f.v := rfl

end BlochKato.Grades
end OAI.NumberTheory.Langlands
