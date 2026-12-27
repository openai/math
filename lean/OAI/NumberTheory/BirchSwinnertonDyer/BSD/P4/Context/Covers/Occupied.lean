module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6.Motion

/-- We test nonempty placement chambers only. -/
lemma nonempty {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)} {s}
    (h : C.Covers G s) : Nonempty (Cab k) := by
    obtain ⟨_,_,g⟩ := h.active
    rw [tasks_eq] at g
    exact ⟨Place.full, by simpa using g.1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
