module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups

/-! Sector specialization compatibility. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {u : R.Place}

def Subsector {v : R.Place} (su : Specialization u) (sv : Specialization v) : Prop :=
  ∀ (a b : ℝ) (A : R.Bundle) (X : A.Cut),
    (u.partOut v a b A.obj).push (su.sp a b A X) = sv.sp a b A X

/-- Grouping of places respecting specialization. Automatic on a trimmed arithmetic. -/
def Groups {ι : Type} {v : ι → R.Place}
    (su : Specialization u) (sv : ∀ i, Specialization (v i)) : Prop :=
  u.Groups v ∧ ∀ i, su.Subsector (sv i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
