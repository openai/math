module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs

/-!
# Matching of tensor-generated classes

We express the canonical correspondence relationally: pairing is determined by
`SameTrace`, which also expresses the characterization by traces. On isomorphism
classes this is a semiring isomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')

/-- Properties of all tensor-generated labels of a `TraceOK` representation. -/
structure TensorOK : Prop where
  ok : ∀ {V}, X.TensorGenerated V → V.TraceOK
  unique : ∀ {V W}, X.TensorGenerated V → X.TensorGenerated W →
    ∀ {ι}, V.SameTrace ι W ι → V.Iso W

/-- `SameTrace` identifies the tensor-generated classes. -/
structure TensorMatch : Prop where
  left : X.TensorOK
  right : Y.TensorOK
  sameTrace : X.SameTrace ι Y ι'
  forth : ∀ {V}, X.TensorGenerated V →
    ∃ W, Y.TensorGenerated W ∧ V.SameTrace ι W ι'
  back : ∀ {W}, Y.TensorGenerated W →
    ∃ V, X.TensorGenerated V ∧ V.SameTrace ι W ι'
  dim : ∀ {V W}, X.TensorGenerated V → Y.TensorGenerated W → V.SameTrace ι W ι' →
    V.dim = W.dim
  roots : ∀ {V W}, X.TensorGenerated V → Y.TensorGenerated W → V.SameTrace ι W ι' →
    ∀ᶠ v : FinPlace F in cofinite, SameRoots ι ι' (V.aFrobRoots v) (W.aFrobRoots v)

/-- Bundling one member of a potentially matched family (for stating endpoints). -/
structure TraceMember (F : Type) [Field F] [NumberField F] where
  p : ℕ
  [prime : Fact p.Prime]
  X : FRep (QpBar p) (AbsGal F)
  ι : AlgClosure ℚ →+* QpBar p
  ok : X.TraceOK

attribute [instance] TraceMember.prime

/-- Agreement of degree-one traces. -/
def TraceMember.Agrees (a b : TraceMember F) : Prop :=
  a.X.SameTrace a.ι b.X b.ι

end OAI.NumberTheory.Langlands.FRep
