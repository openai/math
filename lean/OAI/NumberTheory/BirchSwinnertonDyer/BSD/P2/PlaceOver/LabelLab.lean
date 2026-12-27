module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOverDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver

variable {v : Place ℚ}

/-- Inclusion into the labels. -/
def lab (x : PlaceOver v) : Label := .inl x.1

@[simp] lemma lab_mem (x : PlaceOver v) : lab x ∈ Label.baseSet v := ⟨_, x.2, rfl⟩

@[simp] lemma atBase_lab (x : PlaceOver v) : Pole.atBase v x.lab = 1 := by
  simp [Pole.atBase_apply]

lemma atBase_lab_of_ne (x : PlaceOver v) {w} (h : v ≠ w) : Pole.atBase w x.lab = 0 := by
  simp [lab, Pole.atBase_inl, x.property, h]

/-- Reason on labels over `v` and off of it. -/
@[elab_as_elim] lemma lab_cases (v : Place ℚ) {motive : Label → Prop} (x : Label)
    (onLab : ∀ y : PlaceOver v, motive y.lab)
    (off : ∀ y ∉ Label.baseSet v, motive y) : motive x := by
  by_cases h : x ∈ Label.baseSet v
  · obtain ⟨y,h,rfl⟩ := h
    exact onLab ⟨y,h⟩
  · exact off x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver
