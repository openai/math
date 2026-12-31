module

public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.TimeGroupArtin
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Rigidity target at infinity

Agreement of contact depths on compact tests determines the compatible
conjugations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace Base

open _root_.MeasureTheory TimeGroup
open scoped ENNReal

variable (B : Base)

/-- Agreement at compact tests. -/
def SeesConj (F : GField) (e : B.infinity.Eval) (c : F.G) : Prop :=
  ∀ b : Profile F.G, b.ContactTest →
    (B.artin F).contactDepth e b = ∫⁻ z, ENNReal.ofReal (b z) ∂archLambda c

/-- Complex conjugation at an evaluation. -/
def conj (F : GField) (e : B.infinity.Eval) : F.G :=
  Classical.epsilon fun c => c ∈ conjugations F ∧ B.SeesConj F e c

structure ConjLaw : Prop where
  mem (F : GField) (e) : B.conj F e ∈ conjugations F
  sees (F e) : B.SeesConj F e (B.conj F e)
  res {F E : GField} (h : F ≤ E) (e) :
    GField.res h (B.conj E e) = B.conj F e
  continuous (F) : Continuous (B.conj F)
  uniform (F : GField) {c : F.G} : c ∈ conjugations F →
    B.infinity.law {e | B.conj F e = c} = (Nat.card (conjugations F) : ℝ≥0∞)⁻¹

end Base

class FundamentalCurve.ArchTheory : Prop where
  conjLaw (B : Base) [B.Valid] : B.ConjLaw

namespace Base
export FundamentalCurve.ArchTheory (conjLaw)
end Base
end OAI.NumberTheory.Langlands
