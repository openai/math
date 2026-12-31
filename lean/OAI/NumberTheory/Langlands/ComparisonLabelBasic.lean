module

public import OAI.NumberTheory.Langlands.FRep.TraceMember.Label
import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.TraceBasic

/-!
# Arithmetic tensor labels and matching
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

/-- Spelling out compatibility. -/
def FullImpl : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'},
    X.TensorMatch ι Y ι' → X.FullMatch ι Y ι'

/-- Arithmetic representations admit duals. -/
class ArithmeticDual : Prop where
  dual {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p} :
    X.Arithmetic ι → X.TraceOK → X.dual.Arithmetic ι

end OAI.NumberTheory.Langlands.WeightMonodromy

namespace OAI.NumberTheory.Langlands.FRep

open WeightMonodromy

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable [LabelTheorem]

lemma Arithmetic.label [ArithmeticDual] (h : X.Arithmetic ι) (hx : X.TraceOK)
    (hv : X.TensorGenerated V) : V.Arithmetic ι := by
  have ok := h.tensorOK hx
  induction hv with
  | self => exact h
  | one => exact arithmetic_one ..
  | prod _ _ a b => exact a.prod b
  | tensor _ _ a b => exact a.tensor b
  | dual hv a => exact ArithmeticDual.dual a (ok.ok hv)
  | sub hv e a => exact a.of_subquotient (ok.ok hv) e.isSubquotient

namespace TraceMember

variable {a b : TraceMember F} {f : ClosureHom F K}
  {Z : FRep (QpBar a.p) (AbsGal K)}

lemma Label.ok (hv : a.Label f Z) (ha : a.X.Arithmetic a.ι) : Z.TraceOK :=
  ((ha.galRes a.ok.2 f).withTate.tensorOK (a.ok.galRes f).withTate).ok hv

lemma Label.arithmetic [ArithmeticDual] (hv : a.Label f Z) (ha : a.X.Arithmetic a.ι) :
    Z.Arithmetic a.ι :=
  (ha.galRes a.ok.2 f).withTate.label (a.ok.galRes f).withTate hv

lemma Agrees.toMatch (ht : a.Agrees b) (full : FullImpl) (ha : a.X.Arithmetic a.ι)
    (f : ClosureHom F K) : a.Match b f := by
  have oka := a.ok.galRes f
  have okb := b.ok.galRes f
  unfold Agrees at ht
  have h := ht.galRes f a.ok.2 b.ok.2
  have ar := ha.galRes a.ok.2 f
  exact {
    with_tate := full (ar.withTate.tensorMatch oka.withTate okb.withTate h.withTate)
    member := ⟨withTate_self _, withTate_self _, h⟩
    tate d := ⟨withTate_line _ _, withTate_line _ _, sameTrace_tateLine ..⟩
    without_tate := full (ar.tensorMatch oka okb h)
  }

end TraceMember

end OAI.NumberTheory.Langlands.FRep
