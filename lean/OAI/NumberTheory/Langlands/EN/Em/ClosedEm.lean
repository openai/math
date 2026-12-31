module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Em

variable {K : LabelKit} {G : Geo K} {A : ALab K}

/-- Closure of the emitters in state space. -/
def closedEm (G : Geo K) (A : ALab K) : Set (State G A.lab) :=
  closure (Set.range (state (A := A)))

theorem mem_closedEm (x : Em G A) : x.state ∈ closedEm G A :=
  subset_closure (Set.mem_range_self _)

end OAI.NumberTheory.Langlands.EN.Em
