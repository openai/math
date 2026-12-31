module

public import OAI.NumberTheory.Langlands.FRep.Arithmetic
public import OAI.NumberTheory.Langlands.Endpoint

/-!
# Comparison endpoints: tensor labels
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep.TraceMember

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

/-- Tensor label with Tate, after restriction to a finite extension. -/
def Label (a : TraceMember F) (f : ClosureHom F K) (V : FRep (QpBar a.p) (AbsGal K)) : Prop :=
  (a.X.galRes f).withTate.TensorGenerated V

/-- Canonical matching by first traces, including generators. We give both variants:
allowing Tate, and also the subsemirings formed without Tate. -/
structure Match (a b : TraceMember F) (f : ClosureHom F K) : Prop where
  with_tate :
    (a.X.galRes f).withTate.FullMatch a.ι (b.X.galRes f).withTate b.ι
  member : a.Label f (a.X.galRes f) ∧ b.Label f (b.X.galRes f) ∧
    (a.X.galRes f).SameTrace a.ι (b.X.galRes f) b.ι
  tate : ∀ d : ℤ, a.Label f (tateLine K a.p d) ∧ b.Label f (tateLine K b.p d) ∧
    (tateLine K a.p d).SameTrace a.ι (tateLine K b.p d) b.ι
  without_tate : (a.X.galRes f).FullMatch a.ι (b.X.galRes f) b.ι

end OAI.NumberTheory.Langlands.FRep.TraceMember
