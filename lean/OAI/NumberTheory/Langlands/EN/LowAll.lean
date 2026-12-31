module

public import OAI.NumberTheory.Langlands.EN.CapDefs

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {A : Lab K}

/-- Lower cap on every value. -/
def LowAll (x : State G A) (t : ℝ) : Prop :=
  ∀ (B : ALab K) (f : Lab.Map A B.lab), Low B f x t

end OAI.NumberTheory.Langlands.EN
