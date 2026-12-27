module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube

/-!
# Cube on a finite set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

/-- Subsets of a finite set, including empty. -/
abbrev Subsets {α : Type*} (s : Finset α) := {t : Finset α // t ⊆ s}

instance {α : Type*} (s : Finset α) : Finite (Subsets s) :=
  (s.powerset.finite_toSet.subset (t := {t | t ⊆ s})
    fun _ h => Finset.mem_powerset.mpr h).to_subtype

variable {I : Type*} [LinearOrder I]

/-- Cube on a finite set of vertices. -/
def cubeFr (s : Finset I) : Cell (Subsets s) :=
  (cube I).restrict {t | t ⊆ s} ⟨fun _ _ _ hhi _ h => le_trans h.2 hhi⟩

@[simp] lemma cubeFr_deg (s : Finset I) (t : Subsets s) :
    (cubeFr s).deg t = t.val.card := rfl
lemma cubeFr_inc (s : Finset I) (t u : Subsets s) :
    (cubeFr s).inc t u = (cube I).inc t.val u.val := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
