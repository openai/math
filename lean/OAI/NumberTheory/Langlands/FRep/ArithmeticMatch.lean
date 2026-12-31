module

public import OAI.NumberTheory.Langlands.FRep.Arithmetic
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.GlobalRes
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.FRep.TensorBasic
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SparseBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Arithmetic comparison after twisting

Adjoin the Tate line. Then twisting doesn't change the tensor category.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

open Langlands.WeightMonodromy

lemma SparseSameTrace.tate (h : X.SparseSameTrace ι Y ι') (n : ℤ) :
    (X.tate n).SparseSameTrace ι (Y.tate n) ι' :=
  (h.tensor (sameTrace_tateLine F ι ι' n)).congr (X.tensor_tateLine n) (Y.tensor_tateLine n)

section

variable [RecognitionTheorem]

lemma Arithmetic.sameTrace_of_sparse (h : X.Arithmetic ι) (hx : X.TraceOK) (hy : Y.TraceOK)
    (ht : X.SparseSameTrace ι Y ι') : X.SameTrace ι Y ι' := by
  obtain ⟨d, E, β, h⟩ := h
  have p := RecognitionTheorem.compare (hx.tate d) (hy.tate d)
    (RecognitionTheorem.arithmetic (hx.tate d) h) (ht.tate d)
  exact (sameTrace_tate_iff d).mp (p.sameTrace (hx.tate d).2 (hy.tate d).2)

lemma Arithmetic.eventually_recognized (h : X.Arithmetic ι) (hx : X.TraceOK) :
    ∀ᶠ d in atTop, ∃ E β, (X.tate d).Recognized ι E β := by
  filter_upwards [h.eventually_bound] with d hd
  obtain ⟨_, _, b⟩ := hd
  exact ⟨_, _, RecognitionTheorem.arithmetic (hx.tate d) b⟩

end

lemma Arithmetic.of_subquotient [RecognitionTheorem] [ConstituentFieldTheorem]
    (h : X.Arithmetic ι) (hx : X.TraceOK) (hv : V.IsSubquotient X) :
    V.Arithmetic ι := by
  obtain ⟨d, E, β, hr⟩ := (h.eventually_recognized hx).exists
  have hv' : (V.tate d).IsSubquotient (X.tate d) := hv.twist _
  obtain ⟨D, b⟩ := ConstituentFieldTheorem.integralBound (hx.tate d) hr hv'
  exact ⟨d, D, β, b.arithmeticBound⟩

section

variable [LabelTheorem]

lemma Arithmetic.tensorMatch (h : X.Arithmetic ι) (hx : X.TraceOK) (hy : Y.TraceOK)
    (ht : X.SameTrace ι Y ι') : X.TensorMatch ι Y ι' := by
  obtain ⟨d, E, β, h⟩ := h
  have x := (hx.tate d).withTate
  have y := (hy.tate d).withTate
  have r := RecognitionTheorem.arithmetic x h.withTate
  have m := (LabelTheorem.compareLabels x y r (ht.tate d).withTate).toTensorMatch
  have : m.Matches X Y := ⟨X.tate_withTate d, Y.tate_withTate d, ht⟩
  exact this.restrict

lemma Arithmetic.tensorOK (h : X.Arithmetic ι) (hx : X.TraceOK) : X.TensorOK :=
  (h.tensorMatch hx hx h.sameTrace).left

end

lemma UniformJordanField.trace (h : X.UniformJordanField ι E) (hx : X.FinitelyRamified) :
    X.UniformTraceField ι E := by
  intro K _ _ f V hv
  filter_upwards [(hx.galRes f).eventually_bigGood.degreeOne] with v good
  exact descent_aFrobTrace_of_roots (h f hv v good).roots

omit [NumberField F] in
lemma UniformTraceField.tensorGenerated (h : X.UniformTraceField ι E)
    (hv : X.TensorGenerated V) : V.UniformTraceField ι E :=
  fun f _ hw => h f ((hv.comp f.galMap.toMonoidHom).trans hw)

section

variable [TraceTheorem]

lemma ArithmeticBound.uniform {d : ℤ} (h : (X.tate d).ArithmeticBound ι E β)
    (hx : X.TraceOK) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      ∀ {p' : ℕ} [Fact p'.Prime] {Y : FRep (QpBar p') (AbsGal F)}
        {ι' : AlgClosure ℚ →+* QpBar p'},
        Y.TraceOK → X.SameTrace ι Y ι' → Y.withTate.UniformTraceField ι' D := by
  have x := (hx.tate d).withTate
  have r := RecognitionTheorem.arithmetic x h.withTate
  obtain ⟨D, he, hD, hd⟩ := TraceTheorem.uniform x r
  refine ⟨D, he, hD, ?_⟩
  intro p' _ Y ι' hy ht
  have y := (hy.tate d).withTate
  intro _ _ _ f
  exact UniformTraceField.tensorGenerated
    (UniformJordanField.trace (hd y (ht.tate d).withTate) y.2)
    ((Y.tate_withTate d).prod ((Y.tate d).withTate_line 1)) f

lemma Arithmetic.uniform (h : X.Arithmetic ι) (hx : X.TraceOK) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧
      X.withTate.UniformTraceField ι D := by
  have ht := h.sameTrace
  obtain ⟨_, _, _, b⟩ := h
  obtain ⟨_, _, fd, hd⟩ := b.uniform hx
  exact ⟨_, fd, hd hx ht⟩

end

end OAI.NumberTheory.Langlands.FRep
