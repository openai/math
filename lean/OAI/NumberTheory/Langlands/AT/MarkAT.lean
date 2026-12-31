module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.PP.Mark

/-!
# The range of a natural transformation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

open scoped Ac

variable {C D : Ac.{u}} [Abel D] {F G : AF C D}

def AT.rangeMark (α : AT F G) : G.pp.Mark where
  val X := (α.app X).range
  stable {X Y} f := by
    change (G.map f).push (α.app X).range ≤ (α.app Y).range
    rintro y ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨(F.map f) x, ?_⟩
    rw [← Mor.seq_apply, α.natural, Mor.seq_apply]

end OAI.NumberTheory.Langlands
