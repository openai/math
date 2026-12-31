module

public import OAI.NumberTheory.Langlands.BraidSupport
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.GField.Qi

/-!
# Rigidity criterion at infinity

Intermediate goal for Paper II O10+O12. At Q(i), depths at different evaluations
never order two compact tests in opposite ways. On every level, support at an
evaluation is itself closed under multiplication.
-/

public section
namespace OAI.NumberTheory.Langlands.Base

structure Rigidity (B : Base) : Prop where
  noCross {a b : Profile GField.qi.G} (ha : a.ContactTest) (hb : b.ContactTest)
      (e d : B.infinity.Eval) :
    let m := B.artin GField.qi
    m.contactDepth e a < m.contactDepth e b →
    m.contactDepth d a ≤ m.contactDepth d b
  mul (F : GField) (e : B.infinity.Eval) {x y} :
    x ∈ (B.artin F).depthSupport e → y ∈ (B.artin F).depthSupport e →
    x * y ∈ (B.artin F).depthSupport e

end OAI.NumberTheory.Langlands.Base
